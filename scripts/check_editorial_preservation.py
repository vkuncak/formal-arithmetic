#!/usr/bin/env python3
"""Check that the textbook edit preserves the originally delivered Lean source.

Run from any working directory, using only Python's standard library::

    python3 scripts/check_editorial_preservation.py
    python3 scripts/check_editorial_preservation.py --self-test

The checked-in baseline was made from the *original* Jech_Chapter01_Lean.zip,
not from the edited working tree. Its archive path, SHA-256, entry paths, and
original source hashes are recorded in verification/editorial-baseline.json.
The archive is not needed for subsequent checks. To reproduce the baseline::

    python3 scripts/check_editorial_preservation.py \
        --initialize-baseline /path/to/Jech_Chapter01_Lean.zip \
        --baseline /tmp/editorial-baseline.json

An existing baseline is never overwritten by this command. Normal verification
writes verification/editorial-preservation.json and exits nonzero on failure.

This is a deliberately conservative editorial scanner, not Lean's extensible
parser. Outside comments, whitespace separates maximal code atoms; quoted
strings, characters, and identifiers are indivisible atoms containing their
exact source spelling. Thus changes inside literals cannot disappear in a
whitespace/comment mask, and joining or splitting an ordinary code atom is also
detected. Some harmless code reformatting can be rejected: preservation of code,
not permissive reformatting, is the purpose of this check. Interpolated strings
are retained in full, including interpolation expressions and their comments.
Nested comments, escaped quotes, raw strings, character literals, interpolated
strings, and quoted identifiers are recognized independently of Markdown.

Every original top-level /-- metadata block must retain its exact UTF-8 bytes,
order, and position in the noncomment code sequence. New /-! narrative comments
are unrestricted. The only permitted code difference is one import of the new,
prose-only Jech/Chapter01/Introduction.lean in Chapter01.lean. No other new Lean
file in the project source scope is permitted. This does not replace a Lean
build or establish the mathematical correctness of the new explanatory prose.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
from typing import Any
import zipfile


PROJECT_ROOT = Path(__file__).resolve().parents[1]
SCHEMA_VERSION = 1
SCANNER_VERSION = "lean-editorial-atoms-v1"
INTRODUCTION = "Jech/Chapter01/Introduction.lean"
UMBRELLA = "Jech/Chapter01/Chapter01.lean"
INTRODUCTION_MODULE = "Jech.Chapter01.Introduction"
ARCHIVE_PREFIX = "jech-chapter01/"


class PreservationError(ValueError):
    """A malformed source, baseline, or preservation condition was encountered."""


@dataclass(frozen=True)
class Atom:
    kind: str
    text: str
    start: int
    end: int


@dataclass(frozen=True)
class Metadata:
    text: str
    preceding_atoms: int


@dataclass(frozen=True)
class Scan:
    atoms: list[Atom]
    metadata: list[Metadata]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def digest(value: Any) -> str:
    return sha256(canonical_json(value))


def identifier_char(char: str) -> bool:
    # This only prevents an apostrophe or an internal r from being mistaken for
    # the beginning of a literal; ordinary code atoms need no identifier grammar.
    return bool(char) and (char.isalnum() or char in "_'" or
                           ord(char) > 127 and not char.isspace())


def block_comment_end(source: str, start: int) -> int:
    depth, i = 1, start + 2
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif source.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                return i
        else:
            i += 1
    raise PreservationError(f"Unterminated nested block comment at character {start}")


def quoted_identifier_end(source: str, start: int) -> int:
    end = source.find("»", start + 1)
    if end == -1:
        raise PreservationError(f"Unterminated quoted identifier at character {start}")
    return end + 1


def raw_string_end(source: str, start: int) -> int | None:
    if source[start:start + 1] != "r" or (
            start > 0 and identifier_char(source[start - 1])):
        return None
    match = re.match(r'r(#+)?"', source[start:])
    if not match:
        return None
    hashes = match.group(1) or ""
    end = source.find('"' + hashes, start + len(match.group(0)))
    if end == -1:
        raise PreservationError(f"Unterminated raw string at character {start}")
    return end + 1 + len(hashes)


def character_end(source: str, start: int) -> int | None:
    if source[start:start + 1] != "'" or (
            start > 0 and identifier_char(source[start - 1])):
        return None
    match = re.match(
        r"'(?:\\(?:u\{[0-9a-fA-F]+\}|u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|[^\n])|[^'\\\n])'",
        source[start:])
    return start + len(match.group(0)) if match else None


def interpolation_end(source: str, start: int) -> int:
    depth, i = 1, start + 1
    while i < len(source):
        if source.startswith("/-", i):
            i = block_comment_end(source, i)
            continue
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
            continue
        if source[i] == "«":
            i = quoted_identifier_end(source, i)
            continue
        raw = raw_string_end(source, i)
        char = character_end(source, i)
        if raw is not None:
            i = raw
            continue
        if char is not None:
            i = char
            continue
        if source[i] == '"':
            i = string_end(source, i, i > 0 and source[i - 1] == "!")
            continue
        if source[i] == "{":
            depth += 1
        elif source[i] == "}":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise PreservationError(f"Unterminated string interpolation at character {start}")


def string_end(source: str, start: int, interpolated: bool = False) -> int:
    i = start + 1
    while i < len(source):
        if source[i] == "\\":
            i += 2
        elif source[i] == '"':
            return i + 1
        elif interpolated and source.startswith("{{", i):
            i += 2
        elif interpolated and source[i] == "{":
            i = interpolation_end(source, i)
        else:
            i += 1
    raise PreservationError(f"Unterminated string at character {start}")


def scan_lean(source: str) -> Scan:
    """Discard comments, retaining exact literal atoms and metadata contents."""
    atoms: list[Atom] = []
    metadata: list[Metadata] = []
    pending: int | None = None
    i = 0

    def flush(end: int) -> None:
        nonlocal pending
        if pending is not None:
            atoms.append(Atom("code", source[pending:end], pending, end))
            pending = None

    while i < len(source):
        start = i
        if source[i].isspace():
            flush(i)
            i += 1
            continue
        if source.startswith("--", i):
            flush(i)
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
            continue
        if source.startswith("/-", i):
            flush(i)
            i = block_comment_end(source, i)
            if source.startswith("/--", start):
                metadata.append(Metadata(source[start:i], len(atoms)))
            continue
        kind: str | None = None
        end: int | None = None
        if source[i] == "«":
            kind, end = "quoted_identifier", quoted_identifier_end(source, i)
        else:
            raw = raw_string_end(source, i)
            char = character_end(source, i)
            if raw is not None:
                kind, end = "raw_string", raw
            elif char is not None:
                kind, end = "character", char
            elif source[i] == '"':
                kind, end = "string", string_end(
                    source, i, i > 0 and source[i - 1] == "!")
        if kind is not None and end is not None:
            flush(i)
            atoms.append(Atom(kind, source[i:end], i, end))
            i = end
        else:
            if pending is None:
                pending = i
            i += 1
    flush(i)
    return Scan(atoms, metadata)


def atom_values(scan: Scan) -> list[list[str]]:
    return [[atom.kind, atom.text] for atom in scan.atoms]


def fingerprint(scan: Scan) -> dict[str, Any]:
    metadata = [{"sha256": sha256(doc.text.encode("utf-8")),
                 "utf8_bytes": len(doc.text.encode("utf-8")),
                 "preceding_code_atoms": doc.preceding_atoms}
                for doc in scan.metadata]
    return {
        "noncomment_code_atoms": len(scan.atoms),
        "noncomment_code_sha256": digest(atom_values(scan)),
        "metadata_blocks": len(metadata),
        "metadata_sequence_sha256": digest(metadata),
        "metadata": metadata,
    }


def normalize_introduction_import(scan: Scan, source: str) -> Scan:
    """Remove exactly the one authorized import, without masking other code."""
    matches = [i for i in range(len(scan.atoms) - 1)
               if scan.atoms[i].kind == "code" and scan.atoms[i].text == "import"
               and scan.atoms[i + 1].kind == "code"
               and scan.atoms[i + 1].text == INTRODUCTION_MODULE]
    if len(matches) != 1:
        raise PreservationError(
            f"Expected exactly one new Introduction import; found {len(matches)}")
    index = matches[0]
    first, last = scan.atoms[index:index + 2]
    line_start = source.rfind("\n", 0, first.start) + 1
    line_end = source.find("\n", last.end)
    line_end = len(source) if line_end == -1 else line_end
    if source[line_start:first.start].strip() or not re.fullmatch(
            r"[ \t]+", source[first.end:last.start]):
        raise PreservationError("The Introduction import must be a standalone import line")
    trailing = source[last.end:line_end].strip()
    if trailing and not trailing.startswith("--"):
        raise PreservationError("Unexpected text after the Introduction import")
    normalized = scan.atoms[:index] + scan.atoms[index + 2:]
    metadata = [Metadata(doc.text, doc.preceding_atoms -
                         sum(i < doc.preceding_atoms for i in (index, index + 1)))
                for doc in scan.metadata]
    return Scan(normalized, metadata)


def project_source(path: str) -> bool:
    return path == "Jech.lean" or path.startswith("Jech/") and path.endswith(".lean")


def initialize_baseline(archive: Path, output: Path) -> None:
    if output.exists():
        raise PreservationError(f"Baseline already exists; refusing to overwrite {output}")
    archive_bytes = archive.read_bytes()
    files: dict[str, Any] = {}
    with zipfile.ZipFile(archive) as bundle:
        for entry in bundle.infolist():
            if not entry.filename.startswith(ARCHIVE_PREFIX):
                continue
            path = entry.filename[len(ARCHIVE_PREFIX):]
            if not project_source(path):
                continue
            if path in files or ".." in PurePosixPath(path).parts:
                raise PreservationError(f"Duplicate or unsafe archive source path: {path}")
            raw = bundle.read(entry)
            source = raw.decode("utf-8")
            files[path] = {
                "archive_entry": entry.filename,
                "original_source_sha256": sha256(raw),
                "original_source_bytes": len(raw),
                **fingerprint(scan_lean(source)),
            }
    if not files or "Jech.lean" not in files or UMBRELLA not in files:
        raise PreservationError("Archive does not contain the expected Jech source tree")
    if INTRODUCTION in files:
        raise PreservationError("The source archive already contains Introduction.lean")
    baseline = {
        "schema_version": SCHEMA_VERSION,
        "scanner_version": SCANNER_VERSION,
        "purpose": "Preserve the originally delivered Lean code and declaration metadata during the textbook prose edit.",
        "provenance": {
            "archive_name": archive.name,
            "original_workspace_path": str(archive.resolve()),
            "archive_sha256": sha256(archive_bytes),
            "archive_bytes": len(archive_bytes),
            "archive_prefix": ARCHIVE_PREFIX,
            "baseline_source": "Each entry was scanned directly from the original delivered ZIP, not from the edited working tree or the older temporary mask-based baseline.",
        },
        "scope": "Jech.lean and every .lean file under Jech/; dependency and Lake configuration files are outside this editorial check.",
        "comparison": {
            "code": "SHA-256 of canonical UTF-8 JSON [kind, exact source spelling] atoms, with comments and outside-literal whitespace discarded; literal contents are never masked. The conservative atom boundaries can reject harmless code reformatting.",
            "metadata": "Exact UTF-8 bytes of each original top-level /-- block, in order, at the same preceding-code-atom index after the authorized import normalization.",
            "canonical_json": "json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode('utf-8')",
            "interpolation": "The complete string spelling, including interpolation expressions and any comments inside them, is preserved conservatively.",
            "limitations": "An editorial source comparison, not a Lean parser, a proof check, or a validation of the new mathematical prose; the versioned baseline is the trusted comparison input.",
        },
        "allowed_changes": {
            "narrative_comments": "New or revised ordinary and /-! comments; original /-- metadata remains exact.",
            "new_prose_only_file": INTRODUCTION,
            "single_added_import": {"in": UMBRELLA, "module": INTRODUCTION_MODULE},
            "other_new_project_lean_files": False,
        },
        "original_file_count": len(files),
        "original_source_bytes": sum(f["original_source_bytes"] for f in files.values()),
        "files": dict(sorted(files.items())),
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(baseline, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def validate_baseline(baseline: Any) -> dict[str, Any]:
    if not isinstance(baseline, dict) or baseline.get("schema_version") != SCHEMA_VERSION:
        raise PreservationError("Unsupported editorial baseline schema")
    if baseline.get("scanner_version") != SCANNER_VERSION:
        raise PreservationError("The baseline and checker use different scanner versions")
    files = baseline.get("files")
    if not isinstance(files, dict) or not files or any(
            not isinstance(path, str) or not project_source(path)
            or ".." in PurePosixPath(path).parts for path in files):
        raise PreservationError("Invalid project source paths in baseline")
    if len(files) != baseline.get("original_file_count"):
        raise PreservationError("Baseline original file count does not match its entries")
    if "Jech.lean" not in files or UMBRELLA not in files or INTRODUCTION in files:
        raise PreservationError("Baseline is not the expected original project source tree")
    for path, record in files.items():
        try:
            metadata = record["metadata"]
            if len(metadata) != record["metadata_blocks"] or digest(metadata) != record["metadata_sequence_sha256"]:
                raise PreservationError(f"Inconsistent baseline metadata fingerprint: {path}")
            for key in ("original_source_sha256", "noncomment_code_sha256"):
                if re.fullmatch(r"[0-9a-f]{64}", record[key]) is None:
                    raise PreservationError(f"Invalid baseline hash for {path}: {key}")
        except (KeyError, TypeError) as exc:
            raise PreservationError(f"Malformed baseline entry: {path}") from exc
    return files


def verify(root: Path, baseline_path: Path) -> dict[str, Any]:
    baseline_bytes = baseline_path.read_bytes()
    baseline = json.loads(baseline_bytes)
    originals = validate_baseline(baseline)
    errors: list[str] = []
    results: dict[str, Any] = {}
    current = {str(path.relative_to(root).as_posix())
               for path in (root / "Jech").rglob("*.lean") if path.is_file()}
    if (root / "Jech.lean").is_file():
        current.add("Jech.lean")
    missing = sorted(set(originals) - current)
    extra = sorted(current - set(originals) - {INTRODUCTION})
    if missing:
        errors.append("Missing original source files: " + ", ".join(missing))
    if extra:
        errors.append("Unexpected new project Lean files: " + ", ".join(extra))

    import_verified = False
    for path, original in originals.items():
        if path in missing:
            results[path] = {"status": "missing"}
            continue
        try:
            raw = (root / path).read_bytes()
            source = raw.decode("utf-8")
            scanned = scan_lean(source)
            if path == UMBRELLA:
                scanned = normalize_introduction_import(scanned, source)
                import_verified = True
            actual = fingerprint(scanned)
            code_ok = actual["noncomment_code_sha256"] == original["noncomment_code_sha256"]
            content_ok = [m["sha256"] for m in actual["metadata"]] == [
                m["sha256"] for m in original["metadata"]]
            placement_ok = actual["metadata"] == original["metadata"]
            result = {
                "status": "passed" if code_ok and content_ok and placement_ok else "failed",
                "original_source_sha256": original["original_source_sha256"],
                "current_source_sha256": sha256(raw),
                "current_source_bytes": len(raw),
                "noncomment_code_unchanged": code_ok,
                "original_code_atoms": original["noncomment_code_atoms"],
                "current_normalized_code_atoms": actual["noncomment_code_atoms"],
                "original_noncomment_code_sha256": original["noncomment_code_sha256"],
                "current_normalized_noncomment_code_sha256": actual["noncomment_code_sha256"],
                "metadata_content_and_order_unchanged": content_ok,
                "metadata_positions_unchanged": placement_ok,
                "original_metadata_blocks": original["metadata_blocks"],
                "current_metadata_blocks": actual["metadata_blocks"],
                "original_metadata_sequence_sha256": original["metadata_sequence_sha256"],
                "current_metadata_sequence_sha256": actual["metadata_sequence_sha256"],
            }
            results[path] = result
            if not code_ok:
                errors.append(f"Noncomment code changed: {path}")
            if not content_ok:
                errors.append(f"Metadata content, count, or order changed: {path}")
            if not placement_ok:
                errors.append(f"Metadata code positions or content changed: {path}")
        except (OSError, UnicodeError, PreservationError) as exc:
            results[path] = {"status": "failed", "error": str(exc)}
            errors.append(f"{path}: {exc}")

    introduction: dict[str, Any] = {"path": INTRODUCTION, "status": "failed"}
    try:
        raw = (root / INTRODUCTION).read_bytes()
        scanned = scan_lean(raw.decode("utf-8"))
        empty = not scanned.atoms
        introduction.update({"status": "passed" if empty else "failed",
                             "source_sha256": sha256(raw),
                             "source_bytes": len(raw),
                             "noncomment_code_atoms": len(scanned.atoms),
                             "contains_no_noncomment_code": empty})
        if not empty:
            errors.append("Introduction.lean contains noncomment code")
    except (OSError, UnicodeError, PreservationError) as exc:
        introduction["error"] = str(exc)
        errors.append(f"{INTRODUCTION}: {exc}")

    return {
        "schema_version": SCHEMA_VERSION,
        "scanner_version": SCANNER_VERSION,
        "status": "passed" if not errors else "failed",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "baseline": {"path": str(baseline_path.resolve()), "sha256": sha256(baseline_bytes),
                     "original_archive": baseline["provenance"]},
        "comparison": baseline["comparison"],
        "summary": {
            "original_files_checked": len(originals),
            "original_files_passed": sum(r["status"] == "passed" for r in results.values()),
            "original_noncomment_code_atoms": sum(r["noncomment_code_atoms"] for r in originals.values()),
            "original_metadata_blocks": sum(r["metadata_blocks"] for r in originals.values()),
            "missing_original_files": missing,
            "unexpected_new_project_lean_files": extra,
            "single_introduction_import_verified": import_verified,
            "prose_only_introduction_verified": introduction.get("contains_no_noncomment_code", False),
        },
        "authorized_import_exception": {"in": UMBRELLA, "module": INTRODUCTION_MODULE,
                                        "verified": import_verified},
        "new_introduction": introduction,
        "files": results,
        "errors": errors,
    }


def self_test() -> int:
    """Small adversarial scanner checks; no files or Lean builds are involved."""
    count = 0

    def check(condition: bool, explanation: str) -> None:
        nonlocal count
        count += 1
        if not condition:
            raise PreservationError("Scanner self-test failed: " + explanation)

    def values(text: str) -> list[list[str]]:
        return atom_values(scan_lean(text))

    check(values("def x := 1") == values("/-! Prose /- nested -/ -/\ndef /- c -/ x := 1 -- tail"),
          "ordinary, narrative, nested, and line comments must not change code")
    check(values('def x := "a  b"') != values('def x := "a b"'), "spaces inside strings are significant")
    check(values('def x := "a"') != values('def x := "b"'), "literal changes must be detected")
    check(values('"/- comment? -/ -- no"')[0] == ["string", '"/- comment? -/ -- no"'],
          "comment markers in strings must remain literal")
    check(values(r'"escaped \" quote \\ slash"')[0][1] == r'"escaped \" quote \\ slash"',
          "escaped quotes and backslashes must remain exact")
    check(values('r##"/- raw -- \\"##')[0] == ["raw_string", 'r##"/- raw -- \\"##'],
          "raw strings must retain their delimiter and contents")
    check(values("' ' '\\n' x'") == [["character", "' '"], ["character", "'\\n'"], ["code", "x'"]],
          "characters must preserve whitespace and not consume identifier apostrophes")
    check(values('«name /- not a comment -/ "»')[0][0] == "quoted_identifier",
          "quoted identifiers must protect comment and quote characters")
    interpolation = 'm!"outer {{ {s!"inner {x}"} }"'
    check(values(interpolation) == [["code", "m!"], ["string", interpolation[2:]]],
          "nested interpolated strings must remain one exact quoted atom")
    check(values("xy") != values("x y"), "identifier token boundaries must not be erased")
    check(values(":=") != values(": ="), "operator token boundaries must not be erased")
    doc = "/-- A /- nested -/ metadata block. -/"
    scanned = scan_lean("def x := 1\n" + doc + "\ndef y := 2")
    check(scanned.metadata == [Metadata(doc, 4)], "metadata must retain exact bytes and code position")
    check(fingerprint(scan_lean(doc + " def x := 1"))["metadata_sequence_sha256"] !=
          fingerprint(scan_lean(doc.replace("A", "B") + " def x := 1"))["metadata_sequence_sha256"],
          "metadata edits must be detected")
    import_line = "import " + INTRODUCTION_MODULE + "\n"
    import_source = import_line + "import Jech.Chapter01.Naturals\n"
    check(atom_values(normalize_introduction_import(scan_lean(import_source), import_source)) ==
          values("import Jech.Chapter01.Naturals\n"), "only the authorized import must normalize away")
    for malformed in ('"unterminated', '/- outer /- inner -/', '«unterminated', 'r##"unterminated'):
        try:
            scan_lean(malformed)
        except PreservationError:
            check(True, "malformed lexical input rejected")
        else:
            check(False, "malformed lexical input was accepted: " + repr(malformed))
    for invalid_import in ("import Jech.Chapter01.Naturals\n", import_line + import_line,
                           'def text := "import ' + INTRODUCTION_MODULE + '"\n'):
        try:
            normalize_introduction_import(scan_lean(invalid_import), invalid_import)
        except PreservationError:
            check(True, "missing, duplicated, or quoted import rejected")
        else:
            check(False, "invalid import exception was accepted")
    return count


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=PROJECT_ROOT, help="project source root")
    parser.add_argument("--baseline", type=Path, help="baseline JSON; default ROOT/verification/editorial-baseline.json")
    parser.add_argument("--report", type=Path, help="report JSON; default ROOT/verification/editorial-preservation.json")
    parser.add_argument("--initialize-baseline", type=Path, metavar="ORIGINAL_ZIP",
                        help="create a new baseline directly from the original ZIP; refuse to overwrite")
    parser.add_argument("--self-test", action="store_true", help="run only the scanner's in-memory regression checks")
    args = parser.parse_args()
    baseline_path = args.baseline or args.root / "verification/editorial-baseline.json"
    report_path = args.report or args.root / "verification/editorial-preservation.json"
    try:
        tests = self_test()
        if args.self_test:
            print(f"Editorial scanner self-tests: {tests} passed")
            return 0
        if args.initialize_baseline:
            initialize_baseline(args.initialize_baseline, baseline_path)
            print(f"Created editorial baseline: {baseline_path}")
            return 0
        report = verify(args.root, baseline_path)
        report["scanner_self_tests_passed"] = tests
    except (OSError, UnicodeError, json.JSONDecodeError, zipfile.BadZipFile, PreservationError) as exc:
        report = {"schema_version": SCHEMA_VERSION, "scanner_version": SCANNER_VERSION,
                  "status": "failed", "errors": [str(exc)]}
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if report["status"] != "passed":
        for error in report["errors"]:
            print("ERROR: " + error, file=sys.stderr)
        print(f"Editorial preservation FAILED; report: {report_path}", file=sys.stderr)
        return 1
    summary = report["summary"]
    print(f"Editorial preservation passed: {summary['original_files_passed']} original Lean files, "
          f"{summary['original_noncomment_code_atoms']} code atoms, "
          f"{summary['original_metadata_blocks']} exact metadata blocks; "
          "one authorized import and a prose-only Introduction.")
    print(f"Report: {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
