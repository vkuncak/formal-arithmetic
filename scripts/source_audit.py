#!/usr/bin/env python3
"""Complement the compiled Jech audit with source, documentation, and import checks.

Run after the Lean command #audit_jech has written verification/audit-report.json.
This script does not validate proofs. Lean's kernel and the compiled audit do that.
Comment/string masking prevents textual mentions of prohibited constructs from
being mistaken for executable code; nested Lean block comments are supported.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUDIT_MODULE = "Jech/Foundations/AxiomAudit.lean"
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|partial|opaque|native_decide|"
    r"implemented_by|extern|ofReduceBool|ofReduceNat|trustCompiler)\b"
    r"|debug\.skipKernelTC"
)
CHAIN = re.compile(r"\bunivChain(?:_mem|_tg)?\b")
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\n]*?\][ \t]*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|public|partial|unsafe|scoped|local)\s+)*)"
    r"(?P<kind>def|abbrev|theorem|lemma|axiom|opaque|class|structure|inductive)\s+"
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


def inspect_sources(entry: str | None = None) -> dict:
    failures = []
    files = sorted((ROOT / "Jech").rglob("*.lean"))
    if (ROOT / "Jech.lean").exists():
        files.insert(0, ROOT / "Jech.lean")
    if entry:
        # A chapter audit loads only that chapter's import closure. Later
        # chapters must not silently enlarge the Chapter 1 reader contract.
        by_module = {path.relative_to(ROOT).as_posix()[:-5].replace("/", "."): path
                     for path in files}
        selected: set[str] = set()

        def select(module: str) -> None:
            if module in selected:
                return
            selected.add(module)
            if module not in by_module:
                raise ValueError(f"Missing local module in requested import closure: {module}")
            code, _ = mask_lean(by_module[module].read_text(encoding="utf-8"))
            for match in IMPORT.finditer(code):
                if match.group(1).startswith("Jech"):
                    select(match.group(1))

        select(entry)
        files = [path for module, path in by_module.items() if module in selected]
    graph = {}
    all_declarations = []
    first_declarations = {}
    duplicate_declarations = []
    audited_files = []
    source_hashes = {}
    for path in files:
        relative = path.relative_to(ROOT).as_posix()
        source = path.read_text(encoding="utf-8")
        try:
            code, docs = mask_lean(source)
        except ValueError as exc:
            failures.append(f"{relative}: {exc}")
            continue
        module = relative[:-5].replace("/", ".")
        graph[module] = [m.group(1) for m in IMPORT.finditer(code) if m.group(1).startswith("Jech")]
        if relative == AUDIT_MODULE:
            continue
        audited_files.append(relative)
        source_hashes[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
        for found in FORBIDDEN.finditer(code):
            failures.append(f"{relative}:{line_at(source, found.start())}: prohibited code token {found.group()}")
        if relative.startswith("Jech/Chapter"):
            for found in CHAIN.finditer(code):
                failures.append(f"{relative}:{line_at(source, found.start())}: direct universe-chain reference {found.group()}")
        for decl in declarations(source, code, docs, relative):
            all_declarations.append(decl)
            previous = first_declarations.get(decl["name"])
            if previous is not None:
                duplicate_declarations.append({"name": decl["name"],
                    "first": {key: previous[key] for key in ("file", "line")},
                    "duplicate": {key: decl[key] for key in ("file", "line")}})
                failures.append(
                    f"{relative}:{decl['line']}: duplicate public declaration {decl['name']}; "
                    f"first declared at {previous['file']}:{previous['line']}")
            else:
                first_declarations[decl["name"]] = decl
            absent = [k for k, value in decl["documentation_components"].items() if not value]
            if absent:
                failures.append(f"{relative}:{decl['line']}: {decl['name']} lacks documentation components: {', '.join(absent)}")
    active, done = set(), set()
    order = []

    def visit(module: str, trail: list[str]) -> None:
        if module in active:
            failures.append("Local import cycle: " + " -> ".join(trail + [module]))
            return
        if module in done:
            return
        if module not in graph:
            failures.append(f"Missing local module imported by {trail[-1] if trail else 'root'}: {module}")
            return
        active.add(module)
        for dependency in graph[module]:
            visit(dependency, trail + [module])
        active.remove(module)
        done.add(module)
        order.append(module)

    for module in sorted(graph):
        visit(module, [])
    return {
        "status": "failed" if failures else "passed",
        "entry_module": entry,
        "method": "Nested-comment/string-aware source checks; documentation structure; unique qualified public names; local import DAG; comparison with compiled coverage",
        "math_files_checked": audited_files,
        "source_sha256": source_hashes,
        "mathematical_source_declaration_count": len(all_declarations),
        "unique_mathematical_source_declaration_count": len(first_declarations),
        "duplicate_public_declarations": duplicate_declarations,
        "prohibited_code_tokens": FORBIDDEN.pattern,
        "direct_chapter_universe_references": 0 if not any("direct universe-chain" in f for f in failures) else None,
        "tooling_exception": AUDIT_MODULE + " contains only audit metaprogramming, not mathematical declarations",
        "local_import_order": order,
        "declarations": all_declarations,
        "failures": failures,
    }


def write_markdown(report: dict, path: Path, title: str = "Jech development verification report") -> None:
    source = report.get("source_audit", {})
    rows = report.get("declarations", [])
    regularity = [row["name"] for row in rows if row["paths_outside_bootstrap"].get("ConLeche.SetTheory.regularity")]
    lines = [
        "# " + title, "",
        f"Overall status: **{report.get('status', 'missing').upper()}**.", "",
        "## Compiled mathematical declarations", "",
        f"The Lean audit checked {report.get('declaration_count', 0)} public mathematical definitions and theorems.",
        "Its kernel axiom union is `" + "`, `".join(report.get("kernel_axioms", [])) + "`.",
        "No project axiom, placeholder axiom, unsafe dependency, or partial mathematical declaration is permitted.", "",
        "## Universe and Regularity dependencies", "",
        f"{report.get('declarations_with_raw_universe_paths', 0)} declarations have raw body paths to the universe chain.",
        "These inherited dependencies are retained in the JSON report; they have not been eliminated.",
        f"{report.get('universe_paths_outside_bootstrap', '?')} such paths survive the explicitly permitted bootstrap boundaries:", "",
    ]
    lines.extend("- `" + name + "`" for name in report.get("bootstrap_boundaries", []))
    lines += ["", "These boundaries provide the upstream empty set and Infinity. A wrapper name does not establish conservativity.",
              "The body graph resolves actual structure projections; it does not treat every field of the SetTheory class as used.", "",
              "Declarations with Regularity paths outside the bootstrap boundary:", ""]
    lines.extend(["- `" + name + "`" for name in regularity] or ["None."])
    lines += ["", "## Source and coverage checks", "",
              f"Source audit: **{source.get('status', 'not run').upper()}**.",
              f"Checked {len(source.get('math_files_checked', []))} mathematical/audit-entry source files and {source.get('mathematical_source_declaration_count', 0)} public source declarations.",
              "Checks cover documentation structure, prohibited code constructs, direct chapter use of the universe chain, acyclic local imports, and inclusion in the compiled audit.", "",
              "## Limits of the evidence", ""]
    lines.extend("- " + item for item in report.get("limitations", []))
    if source.get("failures"):
        lines += ["", "## Failures", ""] + ["- " + item for item in source["failures"]]
    lines += ["", "## Declaration coverage", "", "| Declaration | Kind | Kernel axioms | Raw universe dependency |", "|---|---|---|---|"]
    for row in rows:
        chain = any(value for key, value in row["raw_body_paths"].items() if key.startswith("ConLeche.SetTheory.univChain"))
        lines.append("| `" + row["name"] + "` | " + row["kind"] + " | " + ", ".join(row["kernel_axioms"]) + " | " + ("Documented bootstrap" if chain else "None in body graph") + " |")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", default="verification/audit-report.json")
    parser.add_argument("--entry", help="Audit only the local import closure of this module")
    parser.add_argument("--title", default="Jech development verification report")
    args = parser.parse_args()
    report_path = ROOT / args.report
    try:
        source = inspect_sources(args.entry)
    except (OSError, ValueError) as exc:
        print("SOURCE AUDIT FAILED: " + str(exc))
        return 1
    if not report_path.exists():
        source["failures"].append("Compiled audit report is missing; run #audit_jech first.")
        report = {"status": "failed"}
    else:
        report = json.loads(report_path.read_text(encoding="utf-8"))
        if report.get("compiled_audit_status") != "passed":
            source["failures"].append("Compiled audit report did not pass.")
        compiled = {row["name"] for row in report.get("declarations", [])}
        for decl in source["declarations"]:
            if decl["kind"] in {"def", "abbrev", "theorem", "lemma", "inductive", "class", "structure"} and decl["name"] not in compiled:
                source["failures"].append(f"Source declaration absent from compiled coverage: {decl['name']} ({decl['file']}:{decl['line']})")
        source_names = {decl["name"] for decl in source["declarations"]}
        for name in sorted(compiled - source_names):
            source["failures"].append(f"Compiled declaration absent from selected source coverage: {name}")
    source["status"] = "failed" if source["failures"] else "passed"
    report["source_audit"] = source
    report["status"] = source["status"]
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    write_markdown(report, report_path.with_suffix(".md"), args.title)
    if source["failures"]:
        print("SOURCE AUDIT FAILED:")
        print("\n".join("- " + failure for failure in source["failures"]))
        return 1
    print(f"Source audit passed: {len(source['math_files_checked'])} files, {source['mathematical_source_declaration_count']} public declarations, no placeholders, direct chapter chain uses, missing documentation, or import cycles.")
    print(f"Reports: {report_path.name} and {report_path.with_suffix('.md').name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
