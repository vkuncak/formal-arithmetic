#!/usr/bin/env python3
"""Build, audit, render, and archive a clean Jech checkpoint.

No upload occurs here. The archive is written only after the complete staged
development compiles and the audits, rendering, tests, and preservation check
pass. The progress ledger distinguishes compiled material from unfinished
textbook scope. Every checkpoint label is immutable: an existing archive is
never overwritten.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DIRECTORIES = ("Jech", "scripts", "docs", "book", "verification", "vendor")
TOP_FILES = ("Jech.lean", "lakefile.lean", "lake-manifest.json", "lean-toolchain", "README.md",
             "JECH_SET_THEORY_FORMALIZATION_INSTRUCTIONS_REFINED.md")
EXCLUDED = {".lake", "__pycache__", ".git", "tmp", "_downloads", "checkpoints"}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".olean", ".ilean", ".o"}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def project_files(root: Path) -> list[Path]:
    files = [root / name for name in TOP_FILES if (root / name).is_file()]
    for name in DIRECTORIES:
        if not (root / name).is_dir():
            continue
        files.extend(path for path in (root / name).rglob("*") if path.is_file()
                     and not (set(path.relative_to(root).parts) & EXCLUDED)
                     and path.suffix not in EXCLUDED_SUFFIXES)
    for path in files:
        if not path.resolve().is_relative_to(root.resolve()):
            raise ValueError(f"A project file resolves outside the project: {path.relative_to(root)}")
    return sorted(files)


def input_snapshot(root: Path) -> dict[str, str]:
    result = {}
    for path in project_files(root):
        relative = path.relative_to(root)
        if relative.parts[0] == "verification":
            if relative.name not in {"chapter01-baseline.json", "editorial-baseline.json"}:
                continue
        if relative.parts[0] == "book":
            if not (re.fullmatch(r"chapter\d+\.json", relative.name) or relative.name == "progress.json"):
                continue
        result[relative.as_posix()] = digest(path)
    return result


def assert_unchanged(before: dict[str, str], after: dict[str, str]) -> None:
    changed = [name for name in sorted(before.keys() | after.keys()) if before.get(name) != after.get(name)]
    if changed:
        raise ValueError("Project inputs changed during checkpoint creation; no checkpoint may be published: " + ", ".join(changed))


def run_step(command: list[str], stage: Path, logfile: str, env: dict[str, str]) -> None:
    path = stage / "verification" / logfile
    path.parent.mkdir(parents=True, exist_ok=True)
    print("Running: " + " ".join(command), flush=True)
    with path.open("w", encoding="utf-8") as log:
        process = subprocess.Popen(command, cwd=stage, env=env, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        assert process.stdout is not None
        for line in process.stdout:
            log.write(line)
            print(line, end="", flush=True)
        code = process.wait()
    if code:
        raise RuntimeError(f"Checkpoint command failed ({code}); inspect {path}")


def create(label: str, output_dir: Path, lake: str | None, keep_build: bool) -> dict:
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", label):
        raise ValueError("Use a checkpoint label containing only letters, numbers, '.', '_', or '-'")
    output_dir.mkdir(parents=True, exist_ok=True)
    archive = output_dir / f"{label}.zip"
    sidecar = output_dir / f"{label}.json"
    if archive.exists() or sidecar.exists():
        raise ValueError("This checkpoint label already exists; choose a new label")
    if not (ROOT / "book/progress.json").is_file():
        raise ValueError("book/progress.json is required before creating a checkpoint")
    source_snapshot = input_snapshot(ROOT)
    staging_parent = ROOT / "tmp/checkpoint-builds"
    staging_parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix=label + "-", dir=staging_parent))
    stage = work / "jech"
    stage.mkdir()
    for path in project_files(ROOT):
        destination = stage / path.relative_to(ROOT)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, destination)
    assert_unchanged(source_snapshot, input_snapshot(stage))
    if list(stage.rglob(".lake")):
        raise ValueError("Clean checkpoint staging unexpectedly contains a Lake cache")
    env = os.environ.copy()
    if lake:
        env["JECH_LAKE"] = lake
    print(f"Clean checkpoint build: {stage}", flush=True)
    run_step(["bash", "scripts/verify.sh"], stage, "checkpoint-build.log", env)
    run_step([sys.executable, "-I", "-S", "-m", "unittest", "discover", "-s", "scripts", "-p", "test_*.py", "-v"],
             stage, "checkpoint-tests.log", env)
    run_step([sys.executable, "-I", "-S", "scripts/render_chapters.py"], stage, "checkpoint-render.log", env)
    run_step([sys.executable, "-I", "-S", "scripts/check_chapter01_preservation.py"],
             stage, "checkpoint-preservation.log", env)
    assert_unchanged(source_snapshot, input_snapshot(ROOT))
    assert_unchanged(source_snapshot, input_snapshot(stage))
    load = lambda name: json.loads((stage / name).read_text(encoding="utf-8"))
    receipt = load("verification/receipt.json")
    rendered = load("book/chapters.render-report.json")
    preservation = load("verification/chapter01-preservation.json")
    overall = load("verification/overall-audit-report.json")
    progress = load("book/progress.json")
    if any(item.get("status") != "passed" for item in (receipt, rendered, preservation, overall)):
        raise ValueError("A required checkpoint verification report did not pass")
    checkpoint = {
        "schema_version": 1, "label": label, "status": "passed",
        "created_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "meaning": "The included development compiles; unfinished textbook scope remains explicit in the progress ledger",
        "clean_build": True, "included_cached_lean_outputs": False,
        "lean": receipt["lean"], "lake": receipt["lake"],
        "compiled_public_declarations": overall["declaration_count"],
        "kernel_axioms": overall["kernel_axioms"],
        "universe_paths_outside_bootstrap": overall["universe_paths_outside_bootstrap"],
        "source_inputs_sha256": source_snapshot,
        "progress": progress, "readers": rendered,
        "chapter01_preservation": preservation,
        "evidence_sha256": {name: digest(stage / name) for name in (
            "verification/receipt.json", "verification/overall-audit-report.json",
            "verification/audit-report.json", "verification/chapter01-preservation.json",
            "verification/finite-fragment-audit.json",
            "verification/checkpoint-build.log", "verification/checkpoint-tests.log",
            "verification/checkpoint-render.log", "verification/checkpoint-preservation.log")},
        "evidence_note": "checkpoint-* logs and this receipt are the current run. Earlier edition-specific reports are retained as historical evidence.",
    }
    (stage / "verification/checkpoint.json").write_text(json.dumps(checkpoint, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    files = project_files(stage)
    created_archive = False
    try:
        with zipfile.ZipFile(archive, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zipped:
            created_archive = True
            for path in files:
                zipped.write(path, Path("jech") / path.relative_to(stage))
        with zipfile.ZipFile(archive) as zipped:
            if zipped.testzip() is not None:
                raise ValueError("Checkpoint ZIP integrity check failed")
            for name, expected in source_snapshot.items():
                if hashlib.sha256(zipped.read("jech/" + name)).hexdigest() != expected:
                    raise ValueError("Archived source differs from the verified source: " + name)
            for chapter in rendered["chapters"]:
                name = f"jech/book/Chapter{chapter['chapter']:02d}.html"
                if hashlib.sha256(zipped.read(name)).hexdigest() != chapter["html_sha256"]:
                    raise ValueError("Archived chapter HTML differs from its render receipt")
        assert_unchanged(source_snapshot, input_snapshot(ROOT))
    except Exception:
        if created_archive:
            archive.unlink(missing_ok=True)
        raise
    checkpoint["archive"] = {"filename": archive.name, "bytes": archive.stat().st_size,
                             "sha256": digest(archive), "file_count": len(files)}
    with sidecar.open("x", encoding="utf-8") as handle:
        json.dump(checkpoint, handle, indent=2, ensure_ascii=False)
        handle.write("\n")
    # Update only generated evidence and readers after the source-stability gate.
    for directory in ("book", "verification"):
        for path in (stage / directory).rglob("*"):
            if not path.is_file() or path.relative_to(stage).as_posix() in source_snapshot:
                continue
            destination = ROOT / path.relative_to(stage)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, destination)
    if not keep_build:
        shutil.rmtree(work)
    print(f"Checkpoint ready: {archive}", flush=True)
    print(f"Receipt: {sidecar}", flush=True)
    return checkpoint


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--label", required=True, help="Unique checkpoint name; existing outputs are never overwritten")
    parser.add_argument("--output-dir", default="checkpoints")
    parser.add_argument("--lake", help="Absolute Lake executable, or use JECH_LAKE/PATH")
    parser.add_argument("--keep-build", action="store_true", help="Retain the clean staging directory for inspection")
    args = parser.parse_args(argv)
    try:
        create(args.label, (ROOT / args.output_dir).resolve(), args.lake, args.keep_build)
    except (OSError, ValueError, RuntimeError, KeyError, zipfile.BadZipFile) as exc:
        print("Checkpoint creation failed: " + str(exc), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
