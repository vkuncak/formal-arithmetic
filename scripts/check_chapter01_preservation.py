#!/usr/bin/env python3
"""Check that extending the book preserves the delivered Chapter 1 exactly.

The baseline is an immutable inventory extracted from the delivered revision 2
archive. The original ZIP is not required to run this check. Changes to the
overall import umbrella and audit tooling are deliberately outside this scope.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def check(root: Path = ROOT) -> dict:
    baseline_path = root / "verification/chapter01-baseline.json"
    baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
    expected = baseline["files"]
    actual_lean = {path.relative_to(root).as_posix() for path in (root / "Jech/Chapter01").rglob("*.lean")}
    expected_lean = {name for name in expected if name.endswith(".lean")}
    failures = []
    if actual_lean != expected_lean:
        failures.append("Chapter01 Lean file inventory changed: " + ", ".join(sorted(actual_lean ^ expected_lean)))
    observed = {}
    for name, digest in expected.items():
        path = root / name
        if not path.is_file():
            failures.append("Missing original file: " + name)
            continue
        observed[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        if observed[name] != digest:
            failures.append("Changed original file: " + name)
    return {"status": "failed" if failures else "passed",
            "scope": "Every delivered Chapter01 Lean file and its rendered HTML, byte for byte",
            "baseline_sha256": hashlib.sha256(baseline_path.read_bytes()).hexdigest(),
            "source_archive": baseline["source_archive"],
            "source_archive_sha256": baseline["source_archive_sha256"],
            "lean_file_count": len(expected_lean), "html_preserved": not any("Chapter01.html" in failure for failure in failures),
            "files_sha256": observed, "excluded_evolution": baseline["excluded_evolution"],
            "failures": failures}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", default="verification/chapter01-preservation.json")
    args = parser.parse_args()
    try:
        report = check()
        path = ROOT / args.report
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    except (OSError, ValueError, KeyError) as exc:
        print("Chapter 1 preservation failed: " + str(exc), file=sys.stderr)
        return 1
    if report["failures"]:
        print("Chapter 1 preservation failed:\n" + "\n".join(report["failures"]), file=sys.stderr)
        return 1
    print(f"Chapter 1 preserved: {report['lean_file_count']} exact Lean files and byte-identical HTML.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
