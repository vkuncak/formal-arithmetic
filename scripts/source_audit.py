#!/usr/bin/env python3
"""Match Lean's compiled audit to the arithmetic sources and hash the inputs."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUDIT_MODULE = "FormalArithmetic/Audit.lean"
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|partial|native_decide|"
    r"implemented_by|extern|ofReduceBool|ofReduceNat|trustCompiler)\b"
    r"|debug\.skipKernelTC"
)
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|public|partial|unsafe|scoped|local)\s+)*)"
    r"(?P<kind>def|abbrev|theorem|lemma|axiom|class|structure|inductive|instance|opaque)\s+"
    r"(?P<name>[A-Za-z_][\w'.]*|«[^»]+»)", re.MULTILINE
)
SCOPE = re.compile(r"^[ \t]*(namespace|section|end)(?:[ \t]+([\w.]+))?[ \t]*(?:\n|$)", re.MULTILINE)
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private)\s+)?import(?:\s+all)?\s+([\w.]+)", re.MULTILINE)


def mask_lean(source: str) -> tuple[str, list[dict]]:
    """Mask comments and strings, preserving offsets/newlines; retain doc spans."""
    chars = list(source)
    docs = []
    i, length = 0, len(source)

    def erase(start: int, end: int) -> None:
        for k in range(start, end):
            if chars[k] != "\n":
                chars[k] = " "

    while i < length:
        if source.startswith("--", i):
            end = source.find("\n", i)
            end = length if end < 0 else end
            erase(i, end)
            i = end
        elif source.startswith("/-", i):
            start, depth = i, 1
            is_doc = source.startswith("/--", i)
            i += 2
            while i < length and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError(f"Unterminated block comment at offset {start}")
            if is_doc:
                docs.append({"start": start, "end": i, "text": source[start + 3:i - 2]})
            erase(start, i)
        elif source[i] == '"':
            start = i
            i += 1
            closed = False
            while i < length:
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    i += 1
            if not closed:
                raise ValueError(f"Unterminated string at offset {start}")
            erase(start, i)
        else:
            i += 1
    return "".join(chars), docs


def line_at(source: str, pos: int) -> int:
    return source.count("\n", 0, pos) + 1


def declarations(source: str, code: str, docs: list[dict], filename: str) -> list[dict]:
    events = [(m.start(), "scope", m) for m in SCOPE.finditer(code)]
    events += [(m.start(), "decl", m) for m in DECL.finditer(code)]
    stack: list[tuple[str, str]] = []
    current = ""
    result = []
    for _, kind, match in sorted(events, key=lambda x: x[0]):
        if kind == "scope":
            action, name = match.group(1), match.group(2)
            if action == "namespace":
                stack.append(("namespace", current))
                current = ".".join(x for x in (current, name) if x)
            elif action == "section":
                stack.append(("section", current))
            elif stack:
                _, current = stack.pop()
            continue
        mods = match.group("mods").split()
        if "private" in mods or "local" in mods:
            continue
        name = match.group("name").strip("«»")
        if name.startswith("_root_."):
            name = name[len("_root_."):]
        else:
            name = ".".join(x for x in (current, name) if x)
        prior = [doc for doc in docs if doc["end"] <= match.start()]
        doc = prior[-1] if prior else None
        if doc is not None:
            gap = code[doc["end"]:match.start()]
            gap = re.sub(r"@\[[\s\S]*?\]", "", gap)
            if gap.strip():
                doc = None
        text = doc["text"] if doc else ""
        components = {
            "source": bool(re.search(r"\bsource\b", text, re.I)),
            "statement_or_definition": bool(re.search(r"\b(?:statement|definition)\b", text, re.I)),
            "proof_or_rationale": bool(re.search(r"\b(?:proof|rationale)\b", text, re.I)),
            "formalization_notes": bool(re.search(r"\bformalization\b", text, re.I)),
        }
        result.append({
            "name": name, "kind": match.group("kind"), "file": filename,
            "line": line_at(source, match.start()),
            "documented": bool(doc), "documentation_components": components,
        })
    return result


def is_test_source(relative: str) -> bool:
    return relative == "FormalArithmetic/Tests.lean" or relative.startswith("FormalArithmetic/Tests/")


def all_lean_source_files(root: Path) -> list[Path]:
    return sorted([root / "FormalArithmetic.lean", *(root / "FormalArithmetic").rglob("*.lean")])


def lean_source_files(root: Path) -> list[Path]:
    """Lean inputs eligible for the chapter manifests."""
    return [path for path in all_lean_source_files(root)
            if (relative := path.relative_to(root).as_posix()) != AUDIT_MODULE
            and not is_test_source(relative)]


def audited_input_files(root: Path) -> list[Path]:
    """Build and audit inputs whose hashes bind the report to the checkout."""
    package_names = ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")
    tooling_names = ("scripts/source_audit.py", "scripts/verify.sh")
    return sorted(all_lean_source_files(root)
                  + [root / name for name in package_names + tooling_names if (root / name).is_file()])


def hashes(paths: list[Path], root: Path) -> dict[str, str]:
    return {path.relative_to(root).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in paths}


def module_name(relative: str) -> str:
    return relative.removesuffix(".lean").replace("/", ".")


def inspect_sources(root: Path) -> dict:
    failures = []
    math_files = lean_source_files(root)
    files = all_lean_source_files(root)
    local_modules = {module_name(path.relative_to(root).as_posix()) for path in files}
    source_declarations = {}
    for path in files:
        relative = path.relative_to(root).as_posix()
        source = path.read_text(encoding="utf-8")
        code, docs = mask_lean(source)
        for found in FORBIDDEN.finditer(code):
            failures.append(f"{relative}:{line_at(source, found.start())}: prohibited code token {found.group()}")
        for imported in IMPORT.finditer(code):
            name = imported.group(1)
            if name.split(".")[0] not in {"Init", "Std", "Lean"} and name not in local_modules:
                failures.append(f"{relative}: unexpected import {name}")
        if path not in math_files:
            continue
        for decl in declarations(source, code, docs, relative):
            name = decl["name"]
            if name in source_declarations:
                failures.append(f"{relative}:{decl['line']}: duplicate public declaration {name}")
            source_declarations[name] = decl
            absent = [key for key, value in decl["documentation_components"].items() if not value]
            if absent:
                failures.append(f"{relative}:{decl['line']}: {name} lacks documentation components: {', '.join(absent)}")
    return {
        "status": "failed" if failures else "passed",
        "entry_module": None,
        "math_files_checked": [path.relative_to(root).as_posix() for path in math_files],
        "source_sha256": hashes(math_files, root),
        "mathematical_source_declaration_count": len(source_declarations),
        "declarations": list(source_declarations.values()),
        "failures": failures,
    }


def validate_report(compiled: dict, source: dict, root: Path) -> None:
    failures = source["failures"]
    if compiled.get("compiled_audit_status") != "passed":
        failures.append("Compiled audit did not pass")
    expected_modules = {module_name(path.relative_to(root).as_posix())
                        for path in all_lean_source_files(root)
                        if path.relative_to(root).as_posix() != AUDIT_MODULE}
    actual_modules = set(compiled["project_modules"])
    if expected_modules != actual_modules:
        failures.append(f"Compiled modules differ from sources. Missing: {sorted(expected_modules - actual_modules)}. "
                        f"Unexpected: {sorted(actual_modules - expected_modules)}.")
    entries = compiled["declarations"]
    compiled_modules = {entry["name"]: entry["module"] for entry in entries}
    if len(compiled_modules) != len(entries) or len(entries) != compiled["declaration_count"]:
        failures.append("Compiled declaration inventory is inconsistent")
    source_modules = {entry["name"]: module_name(entry["file"]) for entry in source["declarations"]}
    for name in sorted(source_modules.keys() - compiled_modules.keys()):
        failures.append(f"Source declaration absent from compiled coverage: {name}")
    for name in sorted(compiled_modules.keys() - source_modules.keys()):
        failures.append(f"Compiled declaration absent from source coverage: {name}")
    for name in sorted(compiled_modules.keys() & source_modules.keys()):
        if source_modules[name] != compiled_modules[name]:
            failures.append(f"Source and compiled modules differ for {name}")
    if json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))["packages"] != []:
        failures.append("The Lake package graph must use bundled Lean libraries only")
    source["status"] = "failed" if failures else "passed"


def write_markdown(report: dict, path: Path) -> None:
    source = report["source_audit"]
    lines = [
        "# Arithmetic verification report", "",
        f"Overall status **{report['status']}**.", "",
        f"Lean checked {report['declaration_count']} public mathematical declarations.",
        f"The source audit matched {len(source['math_files_checked'])} mathematical Lean files.",
        "Imported modules are drawn from the project and the bundled Lean libraries.",
        "Each declaration below lists the axioms found in its transitive dependencies.", "",
        "| Declaration | Kind | Kernel axioms |", "| --- | --- | --- |",
    ]
    for row in report["declarations"]:
        axioms = ", ".join(f"`{name}`" for name in row["kernel_axioms"])
        lines.append(f"| `{row['name']}` | {row['kind']} | {axioms or 'None'} |")
    if source["failures"]:
        lines += ["", "## Audit failures", ""] + [f"- {failure}" for failure in source["failures"]]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiled-report", default="verification/compiled-audit-report.json")
    parser.add_argument("--report", default="verification/overall-audit-report.json")
    args = parser.parse_args()
    try:
        compiled = json.loads((ROOT / args.compiled_report).read_text(encoding="utf-8"))
        source = inspect_sources(ROOT)
        validate_report(compiled, source, ROOT)
        verification = ROOT / "verification"
        report = {
            **compiled,
            "schema_version": 1,
            "status": source["status"],
            "source_audit": source,
            "toolchain": {
                "lean": (verification / "lean-version.txt").read_text(encoding="utf-8").strip(),
                "lake": (verification / "lake-version.txt").read_text(encoding="utf-8").strip(),
            },
            "audited_inputs_sha256": hashes(audited_input_files(ROOT), ROOT),
        }
        report_path = ROOT / args.report
        write_markdown(report, report_path.with_suffix(".md"))
        if source["failures"]:
            for failure in source["failures"]:
                print(f"Source audit failed: {failure}", file=sys.stderr)
            return 1
        report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"Source audit failed: {exc}", file=sys.stderr)
        return 1
    print(f"Source audit matched {report['declaration_count']} public mathematical declarations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
