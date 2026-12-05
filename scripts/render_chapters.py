#!/usr/bin/env python3
"""Render every implemented chapter, with explicit whole-book progress.

The normal command requires a passed compiled/source audit. It derives a
chapter-sized audit view from the overall report, retains its provenance, and
checks that the chapter manifests jointly cover every public mathematical
declaration. The views do not compile or prove anything independently.
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
from pathlib import Path
import re
import sys
from urllib.parse import quote

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import render_textbook as reader
from source_audit import audited_input_files, lean_source_files

ROOT = Path(__file__).resolve().parents[1]
STATUSES = {"completed", "in_progress", "pending"}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def project_path(root: Path, value: str) -> Path:
    result = (root / value).resolve()
    if not result.is_relative_to(root.resolve()):
        raise reader.RenderError(f"Project input escapes the project: {value}")
    return result


def load_progress(path: Path, root: Path = ROOT) -> dict:
    progress = json.loads(path.read_text(encoding="utf-8"))
    rows = progress.get("chapters")
    if not isinstance(rows, list) or not rows:
        raise reader.RenderError("Progress must contain a nonempty chapters list")
    seen: set[int] = set()
    for row in rows:
        if not isinstance(row, dict):
            raise reader.RenderError("Each progress chapter must be an object")
        number = row.get("chapter")
        if isinstance(number, bool) or not isinstance(number, int) or number < 1 or number in seen:
            raise reader.RenderError("Progress chapter numbers must be distinct positive integers")
        seen.add(number)
        if not isinstance(row.get("title"), str) or not row["title"].strip():
            raise reader.RenderError(f"Chapter {number} needs a title")
        if row.get("status") not in STATUSES:
            raise reader.RenderError(f"Chapter {number} has an unrecognized progress status")
        pending = row.get("pending_items")
        if (not isinstance(pending, list) or
                any(not isinstance(title, str) or not title.strip() for title in pending) or
                len(set(pending)) != len(pending)):
            raise reader.RenderError(f"Chapter {number} needs distinct pending item titles")
        completed = row.get("completed_items")
        if not isinstance(completed, list):
            raise reader.RenderError(f"Chapter {number} needs a completed_items list")
        titles: set[str] = set()
        for item in completed:
            if not isinstance(item, dict):
                raise reader.RenderError(f"Chapter {number} completed items must be objects")
            title, theorems = item.get("title"), item.get("theorems")
            if not isinstance(title, str) or not title.strip() or title in titles:
                raise reader.RenderError(f"Chapter {number} needs distinct completed item titles")
            if (not isinstance(theorems, list) or not theorems or
                    any(not isinstance(name, str) or not reader.QUALIFIED_LEAN_NAME.fullmatch(name)
                        for name in theorems) or len(set(theorems)) != len(theorems)):
                raise reader.RenderError(f"Chapter {number} completed item {title!r} needs distinct theorem names")
            titles.add(title)
        if titles.intersection(pending):
            raise reader.RenderError(f"Chapter {number} has an item marked both completed and pending")
        if row["status"] == "completed" and pending:
            raise reader.RenderError(f"Chapter {number} is marked completed but has pending items")
        if row["status"] != "completed" and not pending:
            raise reader.RenderError(f"Unfinished chapter {number} needs pending items")
        if row["status"] == "pending":
            if row.get("manifest") or completed:
                raise reader.RenderError(f"Pending chapter {number} cannot claim implemented items or a reader")
        else:
            if not completed:
                raise reader.RenderError(f"Implemented chapter {number} needs a completed item")
            if not isinstance(row.get("manifest"), str):
                raise reader.RenderError(f"Implemented chapter {number} needs a manifest")
            if not project_path(root, row["manifest"]).is_file():
                raise reader.RenderError(f"Chapter {number} manifest is missing")
            if not isinstance(row.get("summary"), str) or not row["summary"].strip():
                raise reader.RenderError(f"Implemented chapter {number} needs a precise scope summary")
    targets = progress.get("target_chapters")
    if (not isinstance(targets, list) or any(isinstance(n, bool) or not isinstance(n, int) for n in targets)
            or len(set(targets)) != len(targets) or set(targets) != seen):
        raise reader.RenderError("target_chapters must agree exactly with the progress chapter numbers")
    return progress


def validate_hashes(hashes: dict, files: list[Path], root: Path, description: str) -> None:
    paths = {path.relative_to(root).as_posix() for path in files}
    if not hashes or paths != hashes.keys():
        raise reader.RenderError(f"{description} inventory changed since verification: " +
                                 ", ".join(sorted(paths ^ hashes.keys())))
    for name, expected in hashes.items():
        path = project_path(root, name)
        if not path.is_file() or digest(path) != expected:
            raise reader.RenderError(f"{description} changed since verification: {name}. Run scripts/verify.sh")


def validate_compiled_report(audit: dict, root: Path = ROOT) -> dict[str, dict]:
    if (audit.get("status") != "passed" or audit.get("compiled_audit_status") != "passed"
            or audit.get("source_audit", {}).get("status") != "passed"):
        raise reader.RenderError("Rendering requires a passed compiled and source audit; run scripts/verify.sh")
    if audit["source_audit"].get("entry_module") is not None:
        raise reader.RenderError("The chapter renderer requires the overall source audit")
    validate_hashes(audit["source_audit"].get("source_sha256", {}), lean_source_files(root), root, "Lean source")
    validate_hashes(audit.get("audited_inputs_sha256", {}), audited_input_files(root), root, "Audit input")
    entries = audit.get("declarations", [])
    names = [entry["name"] for entry in entries]
    if len(set(names)) != len(names) or len(names) != audit.get("declaration_count"):
        raise reader.RenderError("Compiled declaration inventory is inconsistent")
    return {entry["name"]: entry for entry in entries}


def audit_view(audit: dict, by_name: dict[str, dict], names: set[str], chapter: int,
               audit_path: Path, root: Path = ROOT) -> dict:
    missing = names - by_name.keys()
    if missing:
        raise reader.RenderError("Reader declarations absent from compiled audit: " + ", ".join(sorted(missing)))
    return {"status": "passed", "compiled_audit_status": "passed", "chapter": chapter,
            "scope": "Manifest-selected declarations from the passed overall audit",
            "parent_audit": str(audit_path.relative_to(root)),
            "parent_audit_sha256": digest(audit_path),
            "parent_declaration_count": audit["declaration_count"],
            "declaration_count": len(names), "declarations": [by_name[name] for name in sorted(names)]}


def write_index(progress: dict, reports: dict[int, dict], output: Path) -> None:
    esc = lambda value: html.escape(str(value), quote=True)
    cards = []
    for row in sorted(progress["chapters"], key=lambda entry: (entry["status"] == "pending", entry["chapter"])):
        number, status = row["chapter"], row["status"]
        label = status.replace("_", " ")
        title = f"{number}. {row['title']}"
        if number in reports:
            title_html = f'<a href="Chapter{number:02d}.html">{esc(title)}</a>'
            proof_count = reports[number]["public_declaration_count"]
            count = f'<p class="count">{proof_count} public declarations in this reader</p>'
        else:
            title_html, count = esc(title), ""
        completed = []
        for item in row["completed_items"]:
            links = ", ".join(
                f'<a href="Chapter{number:02d}.html#decl-{quote(name, safe=".")}">{esc(name.rsplit(".", 1)[-1])}</a>'
                for name in item["theorems"]
            )
            completed.append(f'<li>{esc(item["title"])} ({links})</li>')
        pending = "".join(f"<li>{esc(item)}</li>" for item in row["pending_items"])
        inventory = []
        if completed:
            inventory.append(f'<ul aria-label="Verified items">{"".join(completed)}</ul>')
        if pending:
            inventory.append(f'<details><summary>Pending items ({len(row["pending_items"])})</summary><ul>{pending}</ul></details>')
        cards.append(f'<section><span class="status {esc(status)}">{esc(label)}</span><h2>{title_html}</h2>'
                     f'<p>{esc(row.get("summary", "Formalization has not started."))}</p>{count}{"".join(inventory)}</section>')
    model_link = ' · <a href="Chapter15.html">Start with the circuit model</a>' if 15 in reports else ""
    result = '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>''' + esc(reader.BOOK_TITLE) + '''</title><style>
:root{color-scheme:light}*{box-sizing:border-box}body{max-width:960px;margin:0 auto;padding:48px 24px 80px;background:#fcfbf8;color:#26332c;font:18px/1.7 Georgia,serif}h1{font-size:2.5rem;line-height:1.2}h2{font-size:1.4rem;line-height:1.4;font-weight:700}a{color:#275f4b;text-underline-offset:.2em}.intro{color:#526056;max-width:75ch}section{border-top:1px solid #d9dfd8;padding:25px 0}.status{font:700 .72rem/1.5 system-ui,sans-serif;text-transform:uppercase;letter-spacing:.08em;color:#66746a}.completed{color:#236247}.in_progress{color:#8d5b18}.count{font-size:.9rem;color:#677367}details{margin:.6rem 0;font-size:.95rem}summary{cursor:pointer;font-weight:700}ul{padding-left:1.4rem}li{overflow-wrap:anywhere}footer{border-top:1px solid #d9dfd8;margin-top:2rem;padding-top:1rem;font-size:.9rem}@media(max-width:600px){body{padding:25px 18px}h1{font-size:2rem}}@media print{body{max-width:none;background:#fff}details{display:block}details>ul{display:block}}
</style></head><body><h1>''' + esc(reader.BOOK_TITLE) + '''</h1>
<nav aria-label="Book navigation"><a href="''' + reader.LEMMA_INDEX_PAGE + '''">Lemma index</a>''' + model_link + '''</nav>
<p class="intro">A Lean companion to the arithmetic algorithms and circuit models in David M. Russinoff’s <em>Formal Verification of Floating-Point Hardware Design</em>, second edition. Open an available chapter for the mathematics, worked examples, and checked Lean proofs.</p>
''' + "\n".join(cards) + '''
<footer><a href="https://doi.org/10.1007/978-3-030-87181-9">Source monograph</a></footer></body></html>
'''
    output.write_text(result, encoding="utf-8", newline="\n")


def write_lemma_index(progress: dict, references: reader.ReferenceIndex, output: Path) -> None:
    esc = html.escape
    chapters = {f"Chapter{row['chapter']:02d}.html": f"{row['chapter']}. {row['title']}"
                for row in progress["chapters"] if row["status"] != "pending"}
    by_chapter: dict[str, list[reader.LemmaEntry]] = {}
    for entry in sorted(references.lemmas.values(), key=lambda item: item.name.casefold()):
        by_chapter.setdefault(entry.target.page, []).append(entry)
    options = ['<option value="">All chapters</option>']
    sections = []
    for page, entries in sorted(by_chapter.items()):
        options.append(f'<option value="{esc(page)}">{esc(chapters[page])}</option>')
        articles = []
        for entry in entries:
            statement = (f'<div class="english-statement">{entry.statement_html}</div>' if entry.statement_html
                         else '<p class="missing">No single English statement is recorded in the source metadata.</p>')
            lean = (f'<pre><code>{esc(entry.lean)}</code></pre>' if entry.lean else
                    '<p class="missing">The Lean statement is available in its chapter.</p>')
            articles.append(f'<article id="{esc(entry.target.anchor)}" class="lemma-entry">'
                            f'<h3><a class="lemma-name" href="{esc(entry.target.href(""))}">{esc(entry.name)}</a></h3>'
                            f'{statement}{lean}</article>')
        sections.append(f'<details class="lemma-chapter" data-chapter="{esc(page)}">'
                        f'<summary>{esc(chapters[page])} <span>({len(entries)})</span></summary>'
                        + "\n".join(articles) + '</details>')
    index_js = r'''
(() => {
  const search = document.getElementById("lemma-filter");
  const chapter = document.getElementById("lemma-chapter");
  const status = document.getElementById("lemma-count");
  const groups = Array.from(document.querySelectorAll(".lemma-chapter"), group => ({
    group,
    entries: Array.from(group.querySelectorAll(".lemma-entry"), entry => ({
      entry,
      name: entry.querySelector(".lemma-name").textContent.toLowerCase()
    }))
  }));
  const typeset = group => {
    for (const node of group.querySelectorAll("[data-tex]:not([data-index-typeset])")) {
      if (!window.katex) break;
      if (node.closest("[hidden]")) continue;
      window.katex.render(node.dataset.tex, node, {displayMode: node.classList.contains("math-display"),
        throwOnError: false, trust: false, output: "htmlAndMathml"});
      node.dataset.indexTypeset = "";
    }
  };
  const filter = () => {
    const query = search.value.toLowerCase().trim();
    let count = 0;
    for (const {group, entries} of groups) {
      const inChapter = !chapter.value || chapter.value === group.dataset.chapter;
      let matches = 0;
      for (const {entry, name} of entries) {
        const visible = inChapter && name.includes(query);
        entry.hidden = !visible;
        if (visible) matches++;
      }
      group.hidden = !matches;
      if (matches && (query || chapter.value)) group.open = true;
      if (matches && group.open) typeset(group);
      count += matches;
    }
    status.textContent = count + (count === 1 ? " statement" : " statements");
  };
  for (const {group} of groups) group.addEventListener("toggle", () => {
    if (group.open) typeset(group);
  });
  const showTarget = () => {
    if (!location.hash) return;
    let id;
    try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
    const entry = document.getElementById(id);
    if (!entry?.classList.contains("lemma-entry")) return;
    search.value = chapter.value = "";
    filter();
    entry.closest("details").open = true;
    typeset(entry);
    entry.scrollIntoView();
  };
  search.addEventListener("input", filter);
  chapter.addEventListener("change", filter);
  window.addEventListener("hashchange", showTarget);
  showTarget();
})();
'''
    css = '''
:root{color-scheme:light}*{box-sizing:border-box}body{max-width:1050px;margin:0 auto;padding:32px 24px 70px;background:#fcfbf8;color:#26332c;font:18px/1.6 Georgia,serif}a{color:#275f4b;text-underline-offset:.2em}h1{margin-bottom:.3rem}h3{margin:0;font-size:1.05rem;overflow-wrap:anywhere;font-family:monospace}.filters{display:flex;flex-wrap:wrap;align-items:end;gap:1rem;margin:1.25rem 0}.filters label{display:grid;font:600 .9rem/1.5 system-ui,sans-serif}.filters input,.filters select{font:inherit;padding:.45rem;border:1px solid #aab8af;border-radius:.25rem;max-width:100%}.filters input{width:min(28rem,80vw)}.lemma-chapter{border-top:1px solid #d9dfd8;padding:.7rem 0}.lemma-chapter summary{cursor:pointer;font-weight:700}.lemma-chapter summary span,#lemma-count,.missing{color:#526056}.lemma-entry{padding:1rem 0;border-bottom:1px solid #e7e9e3;scroll-margin-top:1rem}.lemma-entry:target{outline:2px solid #69917e;outline-offset:4px}.lemma-entry pre{font-size:.83rem;line-height:1.5;overflow:auto;padding:.6rem .8rem;background:#f0f1ec;border-radius:.25rem;margin:.5rem 0 0;tab-size:2}.english-statement p,.missing{margin:.45rem 0}.math-display{overflow:auto}[hidden]{display:none!important}@media(max-width:600px){body{padding:20px 18px}}
'''
    count = len(references.lemmas)
    document = f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; font-src data:; img-src data:; connect-src 'none'; base-uri 'none'; form-action 'none'">
<title>Lemma index · {reader.BOOK_TITLE}</title>
<style>{reader.embedded_katex_css()}</style><style>{css}</style></head>
<body><nav aria-label="Book navigation"><a href="index.html">{reader.BOOK_TITLE} contents</a></nav>
<main><h1>Lemma index</h1><p>Browse the English and Lean statements by chapter. Select a Lean name to open the checked declaration.</p>
<div class="filters"><label>Filter by Lean name <input id="lemma-filter" type="search" autocomplete="off"></label>
<label>Chapter <select id="lemma-chapter">{"".join(options)}</select></label></div>
<p id="lemma-count" role="status">{count} statements</p>{"".join(sections)}</main>
<script>{reader.embedded_katex_js()}</script><script>{index_js}</script></body></html>
'''
    output.write_text(document, encoding="utf-8", newline="\n")


def render_all(progress_path: Path, audit_path: Path, output_dir: Path,
               root: Path = ROOT, check: bool = False) -> dict:
    progress = load_progress(progress_path, root)
    audit = json.loads(audit_path.read_text(encoding="utf-8"))
    by_name = validate_compiled_report(audit, root)
    implemented = [row for row in progress["chapters"] if row["status"] != "pending"]
    known_manifests = {project_path(root, row["manifest"]) for row in implemented}
    discovered = {path.resolve() for path in (root / "book").glob("chapter[0-9]*.json")}
    if known_manifests != discovered:
        raise reader.RenderError("Progress ledger and chapter manifests disagree: " +
                                 ", ".join(str(path.relative_to(root)) for path in sorted(known_manifests ^ discovered)))
    chapters = []
    covered: set[str] = set()
    for row in sorted(implemented, key=lambda item: item["chapter"]):
        manifest_path = project_path(root, row["manifest"])
        manifest, modules = reader.load_manifest(manifest_path, root)
        if str(manifest.get("chapter")) != str(row["chapter"]):
            raise reader.RenderError(f"Manifest chapter does not match progress: {row['manifest']}")
        if row["status"] == "in_progress" and not re.search(r"checkpoint|in.progress|partial", manifest.get("subtitle", ""), re.I):
            raise reader.RenderError(f"Incomplete chapter {row['chapter']} must identify its checkpoint status in the visible subtitle")
        for module in modules:
            if audit["source_audit"]["source_sha256"].get(module.path) != module.sha256:
                raise reader.RenderError(f"Reader source is not covered by the current source audit: {module.path}")
        names = {decl.qualified_name for module in modules for decl in module.declarations if not decl.is_private}
        theorems = {decl.qualified_name for module in modules for decl in module.declarations
                    if not decl.is_private and decl.kind in {"theorem", "lemma"}}
        for item in row["completed_items"]:
            missing = set(item["theorems"]) - (theorems & by_name.keys())
            if missing:
                raise reader.RenderError(f"Completed item {item['title']!r} needs audited theorems in chapter "
                                         f"{row['chapter']}: {', '.join(sorted(missing))}")
        covered |= names
        chapters.append((row, manifest_path, names, (manifest, modules)))
    if covered != by_name.keys():
        missing = set(by_name) - covered
        extra = covered - by_name.keys()
        raise reader.RenderError(f"Chapter manifests do not cover the compiled development; missing={sorted(missing)}, uncompiled={sorted(extra)}")
    output_dir.mkdir(parents=True, exist_ok=True)
    views = root / "verification" / "chapter-views"
    views.mkdir(parents=True, exist_ok=True)
    references = reader.ReferenceIndex([(f"Chapter{row['chapter']:02d}.html", modules)
                                        for row, _, _, (_, modules) in chapters],
                                       reader.load_numbered_lemma_overrides(root))
    expected_lemmas = {decl.qualified_name for _, _, _, (_, modules) in chapters
                       for module in modules for decl in module.declarations
                       if not decl.is_private and decl.kind in {"theorem", "lemma"}}
    if {entry.name for entry in references.lemmas.values()} != expected_lemmas:
        raise reader.RenderError("Lemma index does not cover the unique public theorems and lemmas")
    reports = {}
    for row, manifest_path, names, loaded in chapters:
        number = row["chapter"]
        view = audit_view(audit, by_name, names, number, audit_path, root)
        view_path = views / f"chapter{number:02d}.json"
        view_path.write_text(json.dumps(view, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        output = output_dir / f"Chapter{number:02d}.html"
        report = reader.build(manifest_path, output, check=check, strict=True, audit_path=view_path,
                              project_root=root, loaded=loaded, references=references)
        report["chapter_progress_status"] = row["status"]
        report["progress_ledger_sha256"] = digest(progress_path)
        output.with_suffix(".render-report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        reports[number] = report
        print(f"Chapter {number}: {row['status']}; {report['public_declaration_count']} public declarations; exact source/math coverage")
    if not check:
        write_index(progress, reports, output_dir / "index.html")
        write_lemma_index(progress, references, output_dir / reader.LEMMA_INDEX_PAGE)
        # The portable index retains its ledger even with a custom output folder.
        if (output_dir / "progress.json").resolve() != progress_path.resolve():
            (output_dir / "progress.json").write_bytes(progress_path.read_bytes())
    summary = {"status": "passed", "html_generated": not check,
               "progress_ledger": str(progress_path.relative_to(root)),
               "progress_ledger_sha256": digest(progress_path),
               "compiled_audit": str(audit_path.relative_to(root)), "compiled_audit_sha256": digest(audit_path),
               "compiled_declaration_count": len(by_name), "reader_declaration_union_count": len(covered),
               "all_compiled_declarations_in_readers": True,
               "lemma_index": {"page": reader.LEMMA_INDEX_PAGE, "count": len(expected_lemmas),
                               "missing_english_statements": sorted(entry.name for entry in references.lemmas.values()
                                                                    if not entry.statement),
                               "missing_lean_statements": sorted(entry.name for entry in references.lemmas.values()
                                                                 if not entry.lean)},
               "chapters": [{"chapter": number, "status": reports[number]["chapter_progress_status"],
                             "public_declarations": reports[number]["public_declaration_count"],
                             "html_sha256": reports[number].get("html_sha256"),
                             "source_bytes": reports[number]["source_bytes"]} for number in sorted(reports)]}
    (output_dir / "chapters.render-report.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--progress", default="book/progress.json")
    parser.add_argument("--audit-report", default="verification/overall-audit-report.json")
    parser.add_argument("--output-dir", default="build/reader")
    parser.add_argument("--check", action="store_true", help="Validate without replacing HTML")
    args = parser.parse_args(argv)
    try:
        report = render_all(project_path(ROOT, args.progress), project_path(ROOT, args.audit_report),
                            (ROOT / args.output_dir).resolve(), check=args.check)
    except (reader.RenderError, OSError, ValueError, KeyError, TypeError) as exc:
        print("Chapter rendering failed: " + str(exc), file=sys.stderr)
        return 1
    print(f"All {len(report['chapters'])} implemented chapters cover {report['compiled_declaration_count']} compiled declarations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
