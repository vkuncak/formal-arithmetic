#!/usr/bin/env python3
"""Render a literate Lean chapter as a self-contained, offline HTML textbook.

The .lean files remain the source of truth. /-! ... -/ comments are narrative;
/-- ... -/ comments attach to declarations as collapsed metadata. Exact source
spans are accounted for, and every module is available intact in the reader.
"""
from __future__ import annotations

import argparse
import base64
import bisect
from dataclasses import dataclass, field
from functools import cached_property
import hashlib
import html
from html.parser import HTMLParser
from itertools import groupby
import json
from pathlib import Path
import re
import sys
from typing import Any
from urllib.parse import quote, unquote, urlparse
from xml.etree.ElementTree import Element, ParseError, fromstring

PROJECT_ROOT = Path(__file__).resolve().parents[1]
ASSETS = Path(__file__).resolve().parent / "textbook_assets"
FIGURE_DIRECTORY = PROJECT_ROOT / "book" / "figures"
sys.dont_write_bytecode = True
sys.path.insert(0, str(ASSETS / "python"))
try:
    import markdown
    from markdown.extensions import Extension
    from markdown.extensions.fenced_code import FencedBlockPreprocessor
    from markdown.inlinepatterns import BACKTICK_RE
    from markdown.treeprocessors import Treeprocessor
    from markdown.util import AtomicString
    from mdx_math import MathExtension
    import pygments
    from pygments import highlight
    from pygments.formatters import HtmlFormatter
    from pygments.lexers import get_lexer_by_name
except ImportError as exc:
    raise SystemExit("Textbook dependency unavailable. Run: python3 -m pip install -r scripts/requirements-textbook.txt\n" + str(exc)) from exc

RENDERER_VERSION = "1.5.0"
BOOK_TITLE = "Formal Arithmetic"
LEMMA_INDEX_PAGE = "lemma-index.html"

NUMBERED_RESULT = re.compile(
    r"\b(?:Definition|Lemma|Theorem|Proposition|Corollary)\s+\d+\.\d+(?:\([ivxlcdm]+\))?"
    r"(?![\w(]|\.\d)")
NUMBERED_LEMMA_OVERRIDES = "numbered-lemmas.json"
SOURCE_LOCATION = re.compile(
    r"Russinoff|Chapters?\s+\d+(?:\s*[–-]\s*\d+)?|(?:pp?\.\s*)?\d+(?:\s*[–-]\s*\d+)?", re.IGNORECASE)
RESULT_LABEL = re.compile(r"^[ ]{0,3}(?:#{1,6}[ \t]+|\*\*)" + NUMBERED_RESULT.pattern, re.MULTILINE)
CHAPTER_MANIFEST = re.compile(r"chapter([0-9]+)\.json")
QUALIFIED_LEAN_NAME = re.compile(r"(?<![\w'.!?])(?:[^\W\d][\w'!?]*\.)+[^\W\d][\w'!?]*")


class RenderError(ValueError):
    """A source, manifest, or coverage invariant failed."""


@dataclass(frozen=True)
class Token:
    kind: str
    start: int
    end: int


@dataclass
class Declaration:
    name: str
    qualified_name: str
    kind: str
    modifiers: list[str]
    start: int
    end: int = 0
    indent: int = 0
    docs: list[Token] = field(default_factory=list)
    anchor: str = ""

    @property
    def is_private(self) -> bool:
        return "private" in self.modifiers or "local" in self.modifiers

    @property
    def is_public_math(self) -> bool:
        return not self.is_private and self.kind != "example"


@dataclass(frozen=True)
class Span:
    kind: str
    start: int
    end: int
    declaration: int | None = None


@dataclass
class ParsedModule:
    path: str
    title: str
    kind: str
    source: str
    anchor: str
    tokens: list[Token]
    declarations: list[Declaration]
    spans: list[Span]
    sha256: str


@dataclass(frozen=True)
class ReferenceTarget:
    page: str
    anchor: str

    def href(self, current_page: str) -> str:
        return (self.page if self.page != current_page else "") + "#" + quote(self.anchor, safe="")


@dataclass(frozen=True)
class LemmaEntry:
    name: str
    target: ReferenceTarget
    statement: str | None
    lean: str

    @cached_property
    def statement_html(self) -> str | None:
        if self.statement is None:
            return None
        return render_markdown(self.statement, self.target.anchor + "-statement")[0]

    def preview(self) -> dict:
        return {"statement": self.statement, "statementHtml": self.statement_html,
                "lean": self.lean}


def identifier_char(c: str) -> bool:
    return c.isalnum() or c in "_'" or (c and ord(c) > 127 and not c.isspace())


def _raw_string_end(text: str, i: int) -> int | None:
    if text[i:i + 1] != "r" or i and identifier_char(text[i - 1]):
        return None
    match = re.match(r'r(#+)?"', text[i:])
    if not match:
        return None
    hashes = match.group(1) or ""
    end = text.find('"' + hashes, i + len(match.group(0)))
    if end < 0:
        raise RenderError(f"Unterminated raw string at character {i}")
    return end + 1 + len(hashes)


def _character_end(text: str, i: int) -> int | None:
    # Apostrophes in Lean identifiers (x', foo'') are not character literals.
    if text[i:i + 1] != "'" or i and identifier_char(text[i - 1]):
        return None
    match = re.match(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|[^\n])|[^'\\\n])'", text[i:])
    return i + len(match.group(0)) if match else None


def _block_comment_end(text: str, i: int) -> int:
    start, depth = i, 1
    i += 2
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                return i
        else:
            i += 1
    raise RenderError(f"Unterminated nested block comment at character {start}")


def _interpolation_end(text: str, i: int) -> int:
    start, depth = i, 1
    i += 1
    while i < len(text):
        if text.startswith("/-", i):
            i = _block_comment_end(text, i)
            continue
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            continue
        raw = _raw_string_end(text, i)
        if raw is not None:
            i = raw
            continue
        char = _character_end(text, i)
        if char is not None:
            i = char
            continue
        if text[i] == '"':
            i = _string_end(text, i, i > 0 and text[i - 1] == "!")
            continue
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if not depth:
                return i + 1
        i += 1
    raise RenderError(f"Unterminated string interpolation at character {start}")


def _string_end(text: str, i: int, interpolated: bool = False) -> int:
    start = i
    i += 1
    while i < len(text):
        if text[i] == "\\":
            i += 2
        elif text[i] == '"':
            return i + 1
        elif interpolated and text.startswith("{{", i):
            i += 2
        elif interpolated and text[i] == "{":
            i = _interpolation_end(text, i)
        else:
            i += 1
    raise RenderError(f"Unterminated string at character {start}")


def lex_lean(source: str) -> tuple[str, list[Token]]:
    """Mask comments/strings without changing offsets; retain outer token spans."""
    masked = list(source)
    tokens: list[Token] = []
    i = 0
    while i < len(source):
        start = i
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
            kind = "line_comment"
        elif source.startswith("/-", i):
            i = _block_comment_end(source, i)
            kind = "narrative" if source.startswith("/-!", start) else "metadata" if source.startswith("/--", start) else "comment"
        elif source[i] == "«":
            end = source.find("»", i + 1)
            if end < 0:
                raise RenderError(f"Unterminated quoted identifier at character {i}")
            i, kind = end + 1, "quoted_identifier"
        else:
            raw = _raw_string_end(source, i)
            char = _character_end(source, i)
            if raw is not None:
                i, kind = raw, "string"
            elif char is not None:
                i, kind = char, "character"
            elif source[i] == '"':
                i, kind = _string_end(source, i, i > 0 and source[i - 1] == "!"), "string"
            else:
                i += 1
                continue
        tokens.append(Token(kind, start, i))
        for pos in range(start, i):
            if kind == "quoted_identifier" and pos in {start, i - 1}:
                continue
            if masked[pos] not in "\r\n":
                masked[pos] = " "
    return "".join(masked), tokens


DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped)\s+)*)"
    r"(?P<kind>def|abbrev|theorem|lemma|inductive|structure|class|instance|example|opaque|axiom)\b"
    r"(?:[ \t]+(?P<name>«[^»]+»|[^\s:({\[\n]+))?", re.MULTILINE
)
SCOPE = re.compile(r"^[ \t]*(?P<kind>namespace|section|end)(?:[ \t]+(?P<name>(?:«[^»]+»|[\w]+)(?:\.(?:«[^»]+»|[\w]+))*))?[ \t]*(?:\r?\n|$)", re.MULTILINE)
CONTEXT_COMMAND = re.compile(
    r"^[ \t]*(?:(?:public|private)\s+)?(?:import(?:\s+all)?|open|namespace|section|end|"
    r"variable|variables|universe|universes|set_option|attribute|export|include|omit|module|"
    r"noncomputable\s+section|syntax|macro_rules|macro|elab|initialize|builtin_initialize|#\w+)\b", re.MULTILINE
)


def _line_indent(source: str, offset: int) -> int:
    line = source[source.rfind("\n", 0, offset) + 1:]
    prefix = re.match(r"[ \t]*", line).group(0)
    return len(prefix.expandtabs(2))


def stable_anchor(prefix: str, key: str) -> str:
    readable = re.sub(r"[^A-Za-z0-9]+", "-", key).strip("-").lower()[-76:] or "item"
    return f"{prefix}-{readable}-{hashlib.sha256(key.encode()).hexdigest()[:10]}"


def parse_module(path: str, title: str, source: str, kind: str = "main") -> ParsedModule:
    masked, tokens = lex_lean(source)
    decls: list[Declaration] = []
    events = [(m.start(), "scope", m) for m in SCOPE.finditer(masked)]
    events += [(m.start(), "decl", m) for m in DECLARATION.finditer(masked)]
    current = ""
    scopes: list[str] = []
    module_name = path.removesuffix(".lean").replace("/", ".")
    for offset, event, match in sorted(events, key=lambda row: (row[0], row[1])):
        if event == "scope":
            action, name = match.group("kind"), match.group("name")
            if name is not None:
                name = source[match.start("name"):match.end("name")].strip("«»")
            if action in {"namespace", "section"}:
                scopes.append(current)
                if action == "namespace":
                    current = name.removeprefix("_root_.") if name and name.startswith("_root_.") else ".".join(p for p in (current, name) if p)
            elif scopes:
                current = scopes.pop()
            continue
        decl_kind = match.group("kind")
        name = match.group("name")
        if name is not None:
            name = source[match.start("name"):match.end("name")]
        if decl_kind not in {"example", "instance"} and not name:
            raise RenderError(f"{path}: declaration without a name at character {offset}")
        if decl_kind == "example" or not name:
            name = decl_kind + "-" + hashlib.sha256(source[offset:offset + 100].encode()).hexdigest()[:10]
        name = name.strip("«»")
        qualified = name[len("_root_."):] if name.startswith("_root_.") else ".".join(p for p in (current, name) if p)
        mods = match.group("mods").split()
        is_private = "private" in mods or "local" in mods
        anchor = stable_anchor("decl", f"{module_name}:{qualified}") if is_private else "decl-" + qualified
        decls.append(Declaration(name, qualified, decl_kind, mods, offset,
                                 indent=_line_indent(source, offset), anchor=anchor))
    starts = [decl.start for decl in decls]
    narratives = [token for token in tokens if token.kind == "narrative"]
    attached: dict[int, int] = {}
    for token in tokens:
        if token.kind != "metadata":
            continue
        index = bisect.bisect_left(starts, token.end)
        if index >= len(decls):
            continue
        decl = decls[index]
        gap = masked[token.end:decl.start]
        crosses_narrative = any(token.end <= narr.start < decl.start for narr in narratives)
        if not gap.strip() and not crosses_narrative:
            decl.docs.append(token)
            attached[token.start] = index
    commands = [(m.start(), _line_indent(source, m.start())) for m in CONTEXT_COMMAND.finditer(masked)]
    fixed_boundaries = starts + [token.start for token in narratives] + list(attached)
    for decl in decls:
        following = [p for p in fixed_boundaries if p > decl.start]
        following += [p for p, indent in commands if p > decl.start and indent <= decl.indent]
        decl.end = min(following, default=len(source))
    special = [Span("narrative", token.start, token.end) for token in narratives]
    special += [Span("metadata", token.start, token.end, index) for index, decl in enumerate(decls) for token in decl.docs]
    special += [Span("declaration", decl.start, decl.end, index) for index, decl in enumerate(decls)]
    special.sort(key=lambda span: (span.start, span.end))
    spans: list[Span] = []
    cursor = 0
    for span in special:
        if span.start < cursor:
            raise RenderError(f"{path}: overlapping source spans at character {span.start}; place narrative comments between complete commands")
        if span.start > cursor:
            spans.append(Span("context", cursor, span.start))
        spans.append(span)
        cursor = span.end
    if cursor < len(source):
        spans.append(Span("context", cursor, len(source)))
    if "".join(source[s.start:s.end] for s in spans) != source:
        raise RenderError(f"{path}: source reconstruction failed")
    if sum(s.end - s.start for s in spans) != len(source):
        raise RenderError(f"{path}: source coverage is not exactly one-to-one")
    return ParsedModule(path, title, kind, source, stable_anchor("module", module_name), tokens,
                        decls, spans, hashlib.sha256(source.encode("utf-8")).hexdigest())


def comment_body(source: str, token: Token | Span) -> str:
    return source[token.start + 3:token.end - 2].strip()


METADATA_FIELD = re.compile(
    r"(?<!\\)\*\*(?P<label>Source|Statement|Definition|Natural-language (?:statement|definition)|"
    r"Proof(?: idea)?|Definition rationale|Rationale|Formalization(?: notes)?|Axiom note)"
    r"(?:[.:]\*\*|\*\*[.:])", re.IGNORECASE)
METADATA_CODE = re.compile(r"^[ ]{0,3}(`{3,}|~{3,}).*?^\s*\1[ \t]*$|(`+).*?\2",
                           re.MULTILINE | re.DOTALL)
THEOREM_SYNTAX = re.compile(r"(?<![\w'.])(?:letI?|where)(?![\w'.])|:=|[()\[\]{}⟨⟩⟦⟧]")


def declaration_metadata(module: ParsedModule, declaration: Declaration) -> dict[str, list[str]]:
    """Read the named fields from attached docs without treating code as labels."""
    fields: dict[str, list[str]] = {}
    for token in declaration.docs:
        text = comment_body(module.source, token)
        masked = METADATA_CODE.sub(lambda m: " " * len(m[0]), text)
        labels = list(METADATA_FIELD.finditer(masked))
        for i, label in enumerate(labels):
            end = labels[i + 1].start() if i + 1 < len(labels) else len(text)
            fields.setdefault(label["label"].casefold(), []).append(text[label.end():end].strip())
    return fields


def lean_statement(module: ParsedModule, declaration: Declaration) -> str:
    """Return the exact written declaration header up to the body delimiter."""
    source = module.source[declaration.start:declaration.end]
    masked, _ = lex_lean(source)
    bracket_pairs = dict(zip("([{⟨⟦", ")]}⟩⟧"))
    brackets = []
    let_assignments = 0
    for token in THEOREM_SYNTAX.finditer(masked):
        word = token[0]
        if word in bracket_pairs:
            brackets.append(bracket_pairs[word])
        elif brackets and word == brackets[-1]:
            brackets.pop()
        elif not brackets:
            if word in {"let", "letI"}:
                let_assignments += 1
            elif word == ":=" and let_assignments:
                let_assignments -= 1
            elif word in {":=", "where"}:
                return source[:token.start()].strip()
    return ""


def result_name(match: re.Match) -> str:
    return " ".join(match[0].split())


def is_direct_result_citation(source: str, match: re.Match) -> bool:
    """Accept a citation consisting of the result label and bibliographic locations."""
    location = source[:match.start()] + "," + source[match.end():]
    parts = (part.strip(" .") for part in location.split(","))
    return all(SOURCE_LOCATION.fullmatch(part) for part in parts if part)


def load_numbered_lemma_overrides(project_root: Path) -> dict[str, list[str]]:
    path = project_root / "book" / NUMBERED_LEMMA_OVERRIDES
    if not path.exists():
        return {}
    try:
        overrides = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise RenderError(f"Cannot read numbered lemma mappings from {path}: {exc}") from exc
    if not isinstance(overrides, dict):
        raise RenderError(f"Expected an object in {path}")
    for name, declarations in overrides.items():
        if (not NUMBERED_RESULT.fullmatch(name) or name.startswith("Definition ") or
                not isinstance(declarations, list) or not declarations or
                any(not isinstance(decl, str) or not QUALIFIED_LEAN_NAME.fullmatch(decl)
                    for decl in declarations) or len(set(declarations)) != len(declarations)):
            raise RenderError(f"Invalid numbered lemma mapping for {name!r} in {path}")
    return overrides


@dataclass(frozen=True)
class MathExpression:
    start: int
    end: int
    delimiter: str
    display: bool
    tex: str
    token: str


@dataclass
class ProtectedMath:
    text: str
    expressions: list[MathExpression]
    dollar_counts: dict[str, int]


def _escaped(text: str, position: int) -> bool:
    preceding = 0
    while position > 0 and text[position - 1] == "\\":
        preceding += 1
        position -= 1
    return preceding % 2 == 1


def protect_markdown_math(text: str) -> ProtectedMath:
    """Reserve complete TeX before Markdown can interpret '<', '&', or tables.

    This is a delimiter scanner, not a replacement Markdown parser. Fenced and
    inline code use Python-Markdown's own patterns. Every source dollar belongs
    to an expression, literal code/HTML, or an escaped literal; an unmatched
    delimiter is an error instead of silently becoming damaged prose.
    """
    fence_starts = {m.start(): m.end() for m in FencedBlockPreprocessor.FENCED_BLOCK_RE.finditer(text)}
    backtick = re.compile(BACKTICK_RE, re.DOTALL)
    tag_pattern = re.compile(r'''<!--.*?--\s*>|</?[A-Za-z][A-Za-z0-9:-]*(?:\s+(?:[^"'<>]|"[^"]*"|'[^']*')*)?\s*/?>''', re.DOTALL)
    environment = re.compile(r"\\begin\{([A-Za-z]+\*?)\}")
    prefix = "LEANPROTECTEDMATH" + hashlib.sha256(text.encode()).hexdigest()[:16].upper() + "X"
    while prefix in text:
        prefix += "X"
    counts = {"source": text.count("$"), "math": 0, "code": 0, "html": 0, "escaped": 0}
    expressions: list[MathExpression] = []
    pieces: list[str] = []
    cursor = i = 0
    indented_code = False

    def skip(end: int, category: str) -> int:
        counts[category] += text[i:end].count("$")
        return end

    while i < len(text):
        if i in fence_starts:
            i = skip(fence_starts[i], "code")
            continue
        if i == 0 or text[i - 1] == "\n":
            line_end = text.find("\n", i)
            line_end = len(text) if line_end < 0 else line_end + 1
            line = text[i:line_end]
            previous_line = text[:max(0, i - 1)].rsplit("\n", 1)[-1]
            if (line.startswith("    ") or line.startswith("\t")) and (indented_code or not previous_line.strip()):
                indented_code = True
                i = skip(line_end, "code")
                continue
            if line.strip():
                indented_code = False
        if text[i] == "`":
            match = backtick.match(text, i)
            if match and match.group(2):
                i = skip(match.end(), "code")
                continue
        if text[i] == "<":
            match = tag_pattern.match(text, i)
            if match:
                end = match.end()
                raw = re.match(r"<([A-Za-z][A-Za-z0-9:-]*)\b", match.group(0))
                if raw and raw.group(1).lower() in {"pre", "code", "script", "style", "textarea", "math"}:
                    closing = re.search(r"</" + re.escape(raw.group(1)) + r"\s*>", text[end:], re.IGNORECASE)
                    end = end + closing.end() if closing else len(text)
                i = skip(end, "html")
                continue
        if text[i] == "$" and _escaped(text, i):
            counts["escaped"] += 1
            i += 1
            continue
        opening = closing = None
        display = False
        env = None
        if text[i] == "$":
            opening = closing = "$$" if text.startswith("$$", i) else "$"
            display = opening == "$$"
        elif text[i] == "\\" and not _escaped(text, i):
            if text.startswith("\\(", i):
                opening, closing = "\\(", "\\)"
            elif text.startswith("\\[", i):
                opening, closing, display = "\\[", "\\]", True
            elif text.startswith(("\\)", "\\]", "\\end{"), i):
                raise RenderError(f"Unmatched closing math delimiter at character {i}")
            else:
                env = environment.match(text, i)
                if env:
                    opening, closing, display = env.group(0), "\\end{" + env.group(1) + "}", True
        if opening is None:
            i += 1
            continue
        start = i
        body_start = start + len(opening)
        end_start = text.find(closing, body_start)
        while end_start >= 0 and (_escaped(text, end_start) or
                                  closing == "$" and (text.startswith("$$", end_start) or text[end_start - 1:end_start] == "$")):
            end_start = text.find(closing, end_start + len(closing))
        if end_start < 0:
            raise RenderError(f"Unmatched math delimiter {opening!r} at character {start}; escape literal dollars or put examples in code")
        if env:
            depth = 1
            markers = re.compile(re.escape(opening) + "|" + re.escape(closing))
            for marker in markers.finditer(text, body_start):
                if _escaped(text, marker.start()):
                    continue
                depth += 1 if marker.group(0) == opening else -1
                if not depth:
                    end_start = marker.start()
                    break
            if depth:
                raise RenderError(f"Unmatched TeX environment at character {start}")
        end = end_start + len(closing)
        tex = text[start:end] if env else text[body_start:end_start]
        if not tex.strip():
            raise RenderError(f"Empty math expression at character {start}")
        token = prefix + str(len(expressions)) + "END"
        expressions.append(MathExpression(start, end, opening, display, tex, token))
        pieces.append(text[cursor:start])
        delimiter = "$$" if display else "$"
        pieces.append(delimiter + token + delimiter)
        counts["math"] += text[start:end].count("$")
        cursor = i = end
    pieces.append(text[cursor:])
    if counts["source"] != sum(counts[key] for key in ("math", "code", "html", "escaped")):
        raise RenderError("A source dollar was not accounted for by the math delimiter scanner")
    return ProtectedMath("".join(pieces), expressions, counts)


class SafeMathAndHeadings(Treeprocessor):
    def __init__(self, md, prefix: str, heading_ids: dict[str, int], collect: bool,
                 protected: ProtectedMath, context_id: str):
        super().__init__(md)
        self.prefix, self.heading_ids, self.collect = prefix, heading_ids, collect
        self.protected, self.context_id = protected, context_id
        self.headings: list[dict] = []
        self.proofs: list[dict] = []
        self.results: dict[str, tuple[str, bool]] = {}
        self.events: list[dict] = []
        self.math_seen: list[str] = []
        self.math_inline = 0
        self.math_display = 0

    def run(self, root):
        reserved = {entry.token: entry for entry in self.protected.expressions}
        for element in root.iter():
            if element.tag == "script" and element.get("type", "").startswith("math/"):
                token = str(element.text or "")
                if token not in reserved:
                    raise RenderError("Markdown discovered math outside the protected source inventory")
                entry = reserved[token]
                display, tex = entry.display, entry.tex
                self.math_seen.append(token)
                element.tag = "span"
                element.attrib.clear()
                element.set("class", "math-display" if display else "math-inline")
                element.set("data-tex", tex)
                element.set("data-math-id", stable_anchor("math", self.context_id + ":" + token))
                element.text = AtomicString(tex)
                self.math_display += int(display)
                self.math_inline += int(not display)
        if sorted(self.math_seen) != sorted(reserved):
            raise RenderError("Markdown lost or duplicated protected math; use markdown=\"1\" for Markdown inside HTML")
        for element in root.iter():
            if re.fullmatch(r"h[1-6]", str(element.tag)):
                level = min(6, int(element.tag[1]) + 1)
                element.tag = f"h{level}"
                if self.collect:
                    text = "".join(element.itertext()).strip()
                    base = stable_anchor("heading", self.prefix + ":" + text)
                    count = self.heading_ids.get(base, 0)
                    self.heading_ids[base] = count + 1
                    anchor = base + (f"-{count + 1}" if count else "")
                    element.set("id", anchor)
                    element.set("data-toc", "true")
                    self.headings.append({"title": text, "id": anchor, "level": level})
        heading_by_id = {entry["id"]: entry for entry in self.headings}
        last_heading = ""

        def visit(element, inside_proof=False):
            nonlocal last_heading
            is_proof = element.tag == "details" and "proof" in element.get("class", "").split()
            if element.get("id") in heading_by_id and not inside_proof:
                heading = heading_by_id[element.get("id")]
                last_heading = heading["title"]
                self.events.append({"kind": "heading", **heading})
            if is_proof:
                summary = next((child for child in element if child.tag == "summary"), None)
                if summary is None or not "".join(summary.itertext()).strip():
                    raise RenderError('A <details class="proof"> block needs a nonempty <summary>')
                title = "".join(summary.itertext()).strip()
                anchor = stable_anchor("proof", self.context_id + ":" + str(len(self.proofs) + 1))
                supplied_open = "open" in element.attrib
                element.attrib.pop("open", None)
                element.set("id", anchor)
                element.set("tabindex", "-1")
                kind = "Solution" if title.casefold().startswith("solution") else "Proof"
                element.set("data-proof-kind", kind.lower())
                proof = {"id": anchor, "summary": title, "kind": kind,
                         "heading": last_heading, "text": " ".join(element.itertext()),
                         "closed_by_default": True, "removed_open_attribute": supplied_open}
                self.proofs.append(proof)
                self.events.append({"kind": "proof", "proof": proof})
            if element.tag == "strong" and not inside_proof and not is_proof:
                if re.fullmatch(r"Statement[.:]?", "".join(element.itertext()).strip(), re.IGNORECASE):
                    self.events.append({"kind": "statement"})
            if not inside_proof and not is_proof:
                if element.get("id") in heading_by_id:
                    self.record_result(element, "".join(element.itertext()), heading=True)
                elif (element.tag == "p" and not (element.text or "").strip() and len(element)
                      and element[0].tag == "strong"):
                    label = element[0]
                    self.record_result(label, "".join(label.itertext()), heading=False)
            for child in element:
                visit(child, inside_proof or is_proof)

        if self.collect:
            visit(root)
        if not self.collect:
            field_label = re.compile(
                r"(?:Source|Statement|Definition|Natural-language (?:statement|definition)|"
                r"Proof(?: idea)?|Definition rationale|Rationale|Formalization(?: notes)?|"
                r"Axiom note)[.:]?", re.IGNORECASE)
            for parent in list(root.iter()):
                for paragraph in list(parent):
                    if paragraph.tag != "p":
                        continue
                    parts = []
                    current = Element("p")
                    current.text = paragraph.text
                    for child in list(paragraph):
                        starts_field = child.tag == "strong" and field_label.fullmatch(
                            "".join(child.itertext()).strip())
                        if starts_field and (len(current) or (current.text or "").strip()):
                            parts.append(current)
                            current = Element("p")
                        paragraph.remove(child)
                        current.append(child)
                    parts.append(current)
                    if len(parts) > 1:
                        at = list(parent).index(paragraph)
                        parent.remove(paragraph)
                        for offset, part in enumerate(parts):
                            parent.insert(at + offset, part)
                    else:
                        paragraph.text = current.text
                        paragraph.extend(list(current))
        return root

    def record_result(self, element: Element, text: str, heading: bool) -> None:
        match = NUMBERED_RESULT.match(text)
        if not match or (not heading and not re.match(r"(?:\s+\([^)]*\))?[.:]", text[match.end():])):
            return
        name = result_name(match)
        if name in self.results and (self.results[name][1] or not heading):
            return
        kind = "heading" if heading else "statement"
        anchor = stable_anchor("result", f"{self.context_id}:{kind}:{name}")
        if heading:
            # Keep the contents link on the heading itself.
            marker = Element("span", {"id": anchor})
            marker.tail, element.text = element.text, None
            element.insert(0, marker)
        else:
            element.set("id", anchor)
        self.results[name] = (anchor, heading)


class ReaderMarkdownExtension(Extension):
    def __init__(self, prefix: str, heading_ids: dict[str, int], collect: bool,
                 protected: ProtectedMath, context_id: str):
        self.prefix, self.heading_ids, self.collect = prefix, heading_ids, collect
        self.protected, self.context_id = protected, context_id
        self.processor: SafeMathAndHeadings | None = None
        super().__init__()

    def extendMarkdown(self, md):
        self.processor = SafeMathAndHeadings(md, self.prefix, self.heading_ids, self.collect,
                                            self.protected, self.context_id)
        # After inline processing (20), before final serialization. Math never
        # becomes an executable script element in the emitted document.
        md.treeprocessors.register(self.processor, "reader_math_headings", 15)
        # Complete TeX is already reserved. Protect real inline HTML tags before
        # the math patterns so literal dollars in attributes stay attributes.
        md.inlinePatterns.register(md.inlinePatterns["html"], "html", 186)


class SafeHtml(HTMLParser):
    """Allow Markdown formatting; render raw executable/remote HTML inert."""
    allowed = {"p", "h1", "h2", "h3", "h4", "h5", "h6", "em", "strong", "code", "pre",
               "blockquote", "ul", "ol", "li", "a", "hr", "br", "table", "thead", "tbody",
               "tr", "th", "td", "del", "sup", "sub", "span", "div", "details", "summary"}
    void = {"hr", "br", "img"}

    def __init__(self, references: ReferenceIndex | None = None, page: str = "",
                 result_anchors: set[str] | None = None):
        super().__init__(convert_charrefs=False)
        self.parts: list[str] = []
        self.references = references
        self.page = page
        self.result_anchors = result_anchors or set()
        self.stack: list[tuple[str, bool]] = []

    def handle_starttag(self, tag, attrs):
        if tag == "img":
            self.add_figure(dict(attrs))
            return
        if tag not in self.allowed:
            self.parts.append(html.escape(self.get_starttag_text()))
            return
        attributes = dict(attrs)
        if tag not in self.void:
            blocked = (tag in {"a", "pre", "summary", "h1", "h2", "h3", "h4", "h5", "h6"}
                       or "data-tex" in attributes or attributes.get("id") in self.result_anchors)
            self.stack.append((tag, blocked or bool(self.stack and self.stack[-1][1])))
        safe = []
        lemma_attribute = ""
        for name, value in attrs:
            value = value or ""
            # 'open', event handlers, arbitrary styles, and the authoring-only
            # 'markdown' attribute are deliberately not emitted.
            if name in {"class", "id", "title", "data-tex", "data-toc", "data-math-id", "data-proof-kind",
                        "colspan", "rowspan", "start", "align", "tabindex"}:
                safe.append((name, value))
            elif name == "href":
                scheme = urlparse(value.strip()).scheme.lower()
                if scheme in {"", "http", "https", "mailto"} and not value.strip().startswith("//"):
                    if tag == "a" and value.startswith("#decl-") and self.references:
                        value = self.references.declaration_href(unquote(value[1:]), self.page) or value
                    if tag == "a" and self.references:
                        lemma_attribute = self.references.lemma_attribute(value, self.page)
                    safe.append((name, value))
        self.parts.append("<" + tag + "".join(f' {name}="{html.escape(value, quote=True)}"' for name, value in safe)
                          + lemma_attribute + ">")

    def add_figure(self, attributes: dict[str, str | None]) -> None:
        source = attributes.get("src") or ""
        match = re.fullmatch(r"reader-figure:([a-z0-9-]+)", source)
        if not match:
            self.parts.append(html.escape(self.get_starttag_text()))
            return
        alt = attributes.get("alt") or ""
        if not alt.strip():
            raise RenderError(f"Figure {source} needs descriptive alternate text")
        path = FIGURE_DIRECTORY / f"{match[1]}.svg"
        try:
            svg = path.read_bytes()
        except OSError as exc:
            raise RenderError(f"Could not read figure {path.name}") from exc
        try:
            root = fromstring(svg)
        except ParseError as exc:
            raise RenderError(f"Invalid SVG figure {path.name}") from exc
        if root.tag != "{http://www.w3.org/2000/svg}svg":
            raise RenderError(f"Expected an SVG figure at {path.name}")
        image = base64.b64encode(svg).decode("ascii")
        description = html.escape(alt, quote=True)
        self.parts.append(f'<img class="reader-figure" alt="{description}" src="data:image/svg+xml;base64,{image}">')

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        if tag not in self.void:
            self.handle_endtag(tag)

    def handle_endtag(self, tag):
        if self.stack and self.stack[-1][0] == tag:
            self.stack.pop()
        self.parts.append(f"</{tag}>" if tag in self.allowed else html.escape(f"</{tag}>"))

    def handle_data(self, data):
        if not self.references or (self.stack and self.stack[-1][1]):
            self.parts.append(html.escape(data, quote=False))
            return
        if self.stack and self.stack[-1][0] == "code":
            self.add_reference(data, self.references.name_href(data, self.page))
            return
        cursor = 0
        for match in NUMBERED_RESULT.finditer(data):
            href = self.references.result_href(result_name(match), self.page)
            if href:
                self.parts.append(html.escape(data[cursor:match.start()], quote=False))
                self.add_reference(match[0], href)
                cursor = match.end()
        self.parts.append(html.escape(data[cursor:], quote=False))

    def add_reference(self, label: str, href: str | None) -> None:
        label = html.escape(label, quote=False)
        attr = self.references.lemma_attribute(href, self.page) if href and self.references else ""
        self.parts.append(f'<a href="{html.escape(href)}"{attr}>{label}</a>' if href else label)

    def handle_entityref(self, name):
        self.parts.append(f"&{name};")

    def handle_charref(self, name):
        self.parts.append(f"&#{name};")

    def handle_comment(self, data):
        self.parts.append(html.escape("<!--" + data + "-->"))


class NarrativeText(HTMLParser):
    def __init__(self, include_proofs: bool = True, include_math: bool = False, include_code: bool = False):
        super().__init__(convert_charrefs=True)
        self.include_proofs, self.include_math, self.include_code = include_proofs, include_math, include_code
        self.stack: list[bool] = []
        self.parts: list[str] = []

    def handle_starttag(self, tag, attrs):
        cls = dict(attrs).get("class", "")
        excluded = ((not self.include_code and tag in {"pre", "code"}) or
                    (not self.include_math and ("math-inline" in cls or "math-display" in cls)) or
                    (not self.include_proofs and tag == "details" and "proof" in cls.split()))
        if tag not in {"br", "hr", "img"}:
            self.stack.append(excluded or (self.stack[-1] if self.stack else False))
        if not excluded:
            self.parts.append(" ")

    def handle_endtag(self, tag):
        if tag not in {"br", "hr"} and self.stack:
            self.stack.pop()
        self.parts.append(" ")

    def handle_data(self, data):
        if not self.stack or not self.stack[-1]:
            self.parts.append(data)


class MathOutputInventory(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.expressions: list[tuple[str, str]] = []
        self.proofs: list[str] = []

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        if "data-tex" in attributes:
            self.expressions.append((attributes.get("data-math-id", ""), attributes["data-tex"]))
        if tag == "details" and "proof" in attributes.get("class", "").split():
            self.proofs.append(attributes.get("id", ""))


def count_words(text: str) -> int:
    return len(re.findall(r"\b[^\W\d_]+(?:['’][^\W\d_]+)*\b", text, re.UNICODE))


def render_markdown(text: str, prefix: str, heading_ids: dict[str, int] | None = None,
                    collect: bool = True, context_id: str | None = None,
                    references: ReferenceIndex | None = None, page: str = "") -> tuple[str, list[dict], int, dict]:
    protected = protect_markdown_math(text)
    context_id = context_id or prefix
    ext = ReaderMarkdownExtension(prefix, heading_ids if heading_ids is not None else {}, collect, protected, context_id)
    md = markdown.Markdown(extensions=["markdown.extensions.fenced_code", "markdown.extensions.tables", "markdown.extensions.sane_lists",
                                     "markdown.extensions.md_in_html", MathExtension(enable_dollar_delimiter=True), ext], output_format="html")
    rendered = md.convert(protected.text)
    result_anchors = {anchor for anchor, _ in ext.processor.results.values()}
    safe = SafeHtml(references, page, result_anchors)
    safe.feed(rendered)
    safe.close()
    result = "".join(safe.parts)
    math_inventory = MathOutputInventory()
    math_inventory.feed(result)
    expected_math = [(stable_anchor("math", context_id + ":" + entry.token), entry.tex) for entry in protected.expressions]
    if sorted(math_inventory.expressions) != sorted(expected_math):
        raise RenderError("Rendered math inventory does not preserve every source expression exactly once")
    if sorted(math_inventory.proofs) != sorted(entry["id"] for entry in ext.processor.proofs):
        raise RenderError('A proof disclosure was not indexed; use class="proof" markdown="1" in a narrative comment')
    words = NarrativeText()
    words.feed(result)
    word_count = count_words("".join(words.parts))
    visible_words = NarrativeText(include_proofs=False)
    visible_words.feed(result)
    visible_text = NarrativeText(include_proofs=False, include_math=True, include_code=True)
    visible_text.feed(result)
    assert ext.processor is not None
    return result, ext.processor.headings, word_count, {
        "inline": ext.processor.math_inline, "display": ext.processor.math_display,
        "source_expression_count": len(protected.expressions), "rendered_expression_count": len(math_inventory.expressions),
        "source_dollar_accounting": protected.dollar_counts, "all_math_accounted": True,
        "expressions": [{"id": expected_math[index][0], "start": entry.start, "end": entry.end,
                         "delimiter": entry.delimiter, "display": entry.display, "tex": entry.tex}
                        for index, entry in enumerate(protected.expressions)],
        "proofs": ext.processor.proofs, "events": ext.processor.events, "results": ext.processor.results,
        "visible_text": " ".join(visible_text.parts),
        "visible_word_count": count_words("".join(visible_words.parts)),
    }


def line_number(source: str, offset: int) -> int:
    return source.count("\n", 0, offset) + 1


def source_locator(module: ParsedModule, start: int, end: int) -> str:
    a, b = line_number(module.source, start), line_number(module.source, max(start, end - 1))
    return f"{module.path}:{a}" if a == b else f"{module.path}:{a}–{b}"


class ReferenceIndex:
    def __init__(self, pages: list[tuple[str, list[ParsedModule]]],
                 numbered_lemma_overrides: dict[str, list[str]] | None = None):
        self.declarations: dict[str, list[ReferenceTarget]] = {}
        self.names: dict[str, str | None] = {}
        self.pages = {page for page, _ in pages}
        self.used_lemmas: dict[str, set[str]] = {}
        lemma_candidates: dict[str, dict[tuple[str, int], LemmaEntry]] = {}
        direct_citations: dict[str, set[str]] = {}
        cited_lemmas: dict[str, set[str]] = {}
        lemma_modules: dict[str, str] = {}
        candidates: dict[str, dict[ReferenceTarget, bool]] = {}
        result_modules: dict[ReferenceTarget, str] = {}
        for page, modules in pages:
            for module in modules:
                for decl in module.declarations:
                    if not decl.is_public_math:
                        continue
                    target = ReferenceTarget(page, decl.anchor)
                    self.declarations.setdefault(decl.anchor, []).append(target)
                    if self.names.setdefault(decl.name, decl.anchor) != decl.anchor:
                        self.names[decl.name] = None
                    if decl.kind in {"theorem", "lemma"}:
                        copies = lemma_candidates.setdefault(decl.anchor, {})
                        position = (module.path, decl.start)
                        if position not in copies:
                            fields = declaration_metadata(module, decl)
                            statements = fields.get("statement", []) + fields.get("natural-language statement", [])
                            if not statements:
                                statements = fields.get("definition", []) + fields.get("natural-language definition", [])
                            statement = (statements[0] or None) if len(statements) == 1 else None
                            copies[position] = LemmaEntry(decl.qualified_name, target, statement,
                                                         lean_statement(module, decl))
                            lemma_modules[decl.anchor] = module.path
                            for source in fields.get("source", []):
                                source = " ".join(source.split())
                                for label in NUMBERED_RESULT.finditer(source):
                                    name = result_name(label)
                                    cited_lemmas.setdefault(name, set()).add(decl.anchor)
                                    if is_direct_result_citation(source, label):
                                        direct_citations.setdefault(name, set()).add(decl.anchor)
                narratives = (span for span in module.spans if span.kind == "narrative")
                for index, span in enumerate(narratives, 1):
                    text = comment_body(module.source, span)
                    if not RESULT_LABEL.search(text):
                        continue
                    context_id = f"{module.anchor}-prose-{index}"
                    _, _, _, stats = render_markdown(text, module.anchor, context_id=context_id)
                    for name, (anchor, heading) in stats["results"].items():
                        target = ReferenceTarget(page, anchor)
                        candidates.setdefault(name, {})[target] = heading
                        result_modules[target] = module.path
        self.lemmas = {anchor: next(iter(copies.values())) for anchor, copies in lemma_candidates.items()
                       if len(copies) == 1}
        anchors_by_name = {entry.name: anchor for anchor, entry in self.lemmas.items()}
        self.results: dict[str, list[ReferenceTarget]] = {}
        self.result_lemmas: dict[str, str] = {}
        self.numbered_lemma_labels: dict[str, list[str]] = {}
        self.grouped_lemmas: dict[str, tuple[str, list[LemmaEntry]]] = {}
        overrides = numbered_lemma_overrides or {}
        for name, targets in candidates.items():
            preferred = [target for target, heading in targets.items() if heading] or list(targets)
            if len({target.anchor for target in preferred}) != 1:
                continue
            self.results[name] = preferred
            if name.startswith("Definition "):
                continue
            target = preferred[0]
            if name in overrides:
                unknown = [decl for decl in overrides[name] if decl not in anchors_by_name]
                if unknown:
                    raise RenderError(f"Unknown numbered lemma for {name}: {', '.join(unknown)}")
                associated = [anchors_by_name[decl] for decl in overrides[name]]
            else:
                numbered_name = "_".join(re.findall(r"[a-z]+|\d+", name.lower()))
                same_name = [anchor for anchor in cited_lemmas.get(name, ())
                             if anchor in self.lemmas and self.lemmas[anchor].name.rsplit(".", 1)[-1] == numbered_name]
                direct = [anchor for anchor in direct_citations.get(name, ()) if anchor in self.lemmas]
                associated = same_name or direct
                if len(associated) > 1:
                    associated = [anchor for anchor in associated if lemma_modules[anchor] == result_modules[target]]
                if len(associated) != 1:
                    continue
            for anchor in associated:
                self.numbered_lemma_labels.setdefault(anchor, []).append(name)
            if len(associated) == 1:
                self.result_lemmas[target.anchor] = associated[0]
            else:
                self.result_lemmas[target.anchor] = target.anchor
                self.grouped_lemmas[target.anchor] = (name, [self.lemmas[anchor] for anchor in associated])

    def declaration_href(self, anchor: str, page: str) -> str | None:
        return self.target_href(self.declarations.get(anchor, []), page)

    def name_href(self, name: str, page: str) -> str | None:
        name = re.sub(r"«([^»]+)»", r"\1", name)
        anchor = "decl-" + name.removeprefix("_root_.")
        # Single-character names in prose usually denote local mathematical variables.
        alias = self.names.get(name) if len(name) > 1 else None
        return self.declaration_href(anchor, page) or (self.declaration_href(alias, page) if alias else None)

    def result_href(self, name: str, page: str) -> str | None:
        return self.target_href(self.results.get(name, []), page)

    def lemma_attribute(self, href: str, page: str) -> str:
        parsed = urlparse(href)
        if parsed.scheme or parsed.netloc or parsed.query or (parsed.path and parsed.path not in self.pages):
            return ""
        anchor = unquote(parsed.fragment)
        anchor = self.result_lemmas.get(anchor, anchor)
        entry = self.lemmas.get(anchor)
        group = self.grouped_lemmas.get(anchor)
        if entry is None and group is None:
            return ""
        name = entry.name if entry is not None else f"numbered:{group[0]}"
        self.used_lemmas.setdefault(page, set()).add(anchor)
        return f' data-lemma="{html.escape(name, quote=True)}"'

    def lemma_previews(self, page: str) -> dict:
        previews = {}
        for anchor in sorted(self.used_lemmas.get(page, ())):
            if anchor in self.lemmas:
                entry = self.lemmas[anchor]
                previews[entry.name] = entry.preview()
                continue
            name, entries = self.grouped_lemmas[anchor]
            statements = [f"{entry.name}\n{entry.statement}" for entry in entries if entry.statement]
            rendered = [f"<p><code>{html.escape(entry.name)}</code></p>{entry.statement_html}"
                        for entry in entries if entry.statement_html]
            previews[f"numbered:{name}"] = {
                "statement": "\n\n".join(statements) or None,
                "statementHtml": "\n".join(rendered) or None,
                "lean": "\n\n".join(entry.lean for entry in entries if entry.lean),
            }
        return previews

    @staticmethod
    def target_href(targets: list[ReferenceTarget], page: str) -> str | None:
        if targets:
            return next((target for target in targets if target.page == page), targets[0]).href(page)
        return None


class BookRenderer:
    def __init__(self, modules: list[ParsedModule], references: ReferenceIndex | None = None, page: str = ""):
        self.modules = modules
        self.page = page
        self.references = references if references is not None else ReferenceIndex([(page, modules)])
        self.code: dict[str, str] = {}
        self.files: dict[str, dict] = {}
        self.search: list[dict] = []
        self.toc: list[dict] = []
        self.heading_ids: dict[str, int] = {}
        self.reports: list[dict] = []
        self.math_reports: list[dict] = []
        self.proofs: list[dict] = []
        self.exercises: list[dict] = []
        self.lexer = get_lexer_by_name("lean4", stripnl=False, stripall=False, ensurenl=False)
        self.formatter = HtmlFormatter(nowrap=True)
        self.group_count = 0

    def record_math(self, module: ParsedModule, context: str, scope: str, stats: dict) -> None:
        self.math_reports.append({"path": module.path, "context": context, "scope": scope,
                                  **{key: stats[key] for key in ("inline", "display", "source_expression_count",
                                     "rendered_expression_count", "source_dollar_accounting", "all_math_accounted", "expressions")}})

    def highlight_declaration(self, code: str, declaration: Declaration) -> str:
        if not QUALIFIED_LEAN_NAME.search(code):
            return highlight(code, self.lexer, self.formatter)
        visual_code = code.replace("\r\n", "\n").replace("\r", "\n")
        masked, _ = lex_lean(visual_code)
        refs = []
        for match in QUALIFIED_LEAN_NAME.finditer(masked):
            anchor = "decl-" + match[0].removeprefix("_root_.")
            href = self.references.declaration_href(anchor, self.page)
            if href and anchor != declaration.anchor:
                refs.append((match.start(), match.end(), href))
        if not refs:
            return highlight(code, self.lexer, self.formatter)
        starts = [start for start, _, _ in refs]

        def reference_at(token):
            index = bisect.bisect_right(starts, token[0]) - 1
            return index if index >= 0 and token[0] < refs[index][1] else None

        parts = []
        tokens = self.lexer.get_tokens_unprocessed(visual_code)
        for index, group in groupby(tokens, reference_at):
            chunk = [(kind, text) for _, kind, text in group]
            markup = pygments.format(chunk, self.formatter)
            if not chunk[-1][1].endswith("\n"):
                markup = markup.removesuffix("\n")
            if index is not None:
                href = refs[index][2]
                attr = self.references.lemma_attribute(href, self.page)
                markup = f'<a href="{html.escape(href)}"{attr}>{markup}</a>'
            parts.append(markup)
        return "".join(parts)

    def code_panel(self, code_id: str, code: str, locator: str, declaration: Declaration | None = None) -> str:
        self.code[code_id] = code
        highlighted = (self.highlight_declaration(code, declaration) if declaration is not None
                       else highlight(code, self.lexer, self.formatter))
        return (f'<div class="code-tools"><span class="code-locator">{html.escape(locator)}</span>'
                f'<button type="button" class="copy-code" data-copy="{html.escape(code_id)}">Copy Lean</button></div>'
                f'<div class="code-pane"><pre><code class="language-lean">{highlighted}</code></pre></div>')

    def render_group(self, module: ParsedModule, spans: list[Span], index: int) -> str:
        significant = [span for span in spans if module.source[span.start:span.end].strip()]
        if not significant:
            return ""
        count = sum(span.kind == "declaration" for span in spans)
        label = "Formal statements and proofs" if count else "Lean context"
        count_text = f' · {count} declaration' + ("s" if count != 1 else "") if count else " · imports, notation, and scope"
        group_id = f"{module.anchor}-formal-{index}"
        body = []
        context_count = 0
        self.group_count += 1
        for span in spans:
            if span.kind == "metadata":
                continue  # Attached to the declaration card immediately below.
            text = module.source[span.start:span.end]
            if not text.strip():
                continue
            if span.kind == "declaration":
                decl = module.declarations[span.declaration]
                code_id = decl.anchor + "-code"
                anchor_attribute = html.escape(decl.anchor)
                visibility = '<span class="decl-kind decl-private">private helper</span>' if decl.is_private else ""
                body.append(f'<article class="declaration" id="{anchor_attribute}" tabindex="-1">'
                            f'<h4 class="declaration-heading"><span class="decl-kind">{html.escape(decl.kind)}</span>'
                            f'{visibility}<a class="decl-name" href="#{anchor_attribute}">{html.escape(decl.qualified_name)}</a></h4>')
                metadata = "\n\n".join(comment_body(module.source, token) for token in decl.docs)
                if metadata:
                    note_html, _, _, note_stats = render_markdown(metadata, decl.anchor, collect=False,
                                                                 context_id=decl.anchor + "-notes",
                                                                 references=self.references, page=self.page)
                    self.record_math(module, decl.anchor + "-notes", "declaration metadata", note_stats)
                    body.append(f'<details class="declaration-notes" id="{anchor_attribute}-notes"><summary>Source and proof notes</summary>'
                                f'<div class="metadata-body">{note_html}</div></details>')
                body.append(f'<details class="lean-code" id="{html.escape(code_id)}"><summary>Lean declaration and proof</summary>'
                            + self.code_panel(code_id, text, source_locator(module, span.start, span.end), decl)
                            + '</details></article>')
                self.search.append({"id": decl.anchor, "title": decl.qualified_name, "kind": "Lean declaration",
                                    "section": module.title, "text": decl.qualified_name + "\n" + metadata + "\n" + text})
            else:
                context_count += 1
                code_id = f"{group_id}-context-{context_count}"
                body.append(f'<details class="context-code" id="{code_id}"><summary>Context and scope</summary>'
                            + self.code_panel(code_id, text, source_locator(module, span.start, span.end)) + '</details>')
                self.search.append({"id": code_id, "title": module.title + " · Lean context", "kind": "Lean context",
                                    "section": module.title, "text": text})
        return (f'<details class="formal-group" id="{group_id}"><summary>{label}'
                f'<span class="formal-count">{count_text}</span></summary><div class="formal-content">'
                + "".join(body) + '</div></details>')

    def render_module(self, module: ParsedModule, number: int, appendix_number: int | None) -> str:
        appendix = appendix_number is not None
        kicker = f"Appendix {appendix_number}" if appendix else f"Section {number:02d}"
        title_id = module.anchor + "-title"
        self.toc.append({"id": module.anchor, "title": module.title, "level": 2, "module": True,
                         "number": str(appendix_number) if appendix else f"{number:02d}", "appendix": appendix})
        pieces = [f'<section class="book-module" id="{module.anchor}" aria-labelledby="{title_id}" data-toc="true">',
                  f'<header class="module-header"><p class="module-kicker">{kicker}</p>'
                  f'<h2 class="module-title" id="{title_id}">{html.escape(module.title)}</h2>'
                  f'<a class="source-link" href="#{module.anchor}-source">{html.escape(module.path)}</a></header>']
        group: list[Span] = []
        group_index = 0
        narrative_index = 0
        narrative_words = 0
        visible_words = 0
        current_exercise = None
        current_heading = module.title
        module_proofs: list[dict] = []
        module_exercises: list[dict] = []
        math_counts = {"inline": 0, "display": 0}
        self.search.append({"id": module.anchor, "title": module.title, "kind": "Section", "section": module.title,
                            "text": module.title + "\n" + module.path})
        for span in module.spans:
            if span.kind != "narrative":
                group.append(span)
                continue
            if group:
                group_index += 1
                pieces.append(self.render_group(module, group, group_index))
                group = []
            narrative_index += 1
            narrative_id = f"{module.anchor}-prose-{narrative_index}"
            text = comment_body(module.source, span)
            rendered, headings, words, math = render_markdown(text, module.anchor, self.heading_ids,
                                                            context_id=narrative_id,
                                                            references=self.references, page=self.page)
            narrative_words += words
            visible_words += math["visible_word_count"]
            self.record_math(module, narrative_id, "narrative", math)
            for key in math_counts:
                math_counts[key] += math[key]
            pieces.append(f'<div class="narrative" id="{narrative_id}" tabindex="-1">{rendered}</div>')
            for heading in headings:
                self.toc.append(dict(heading, module=False, appendix=appendix))
                self.search.append({"id": heading["id"], "title": heading["title"], "kind": "Heading",
                                    "section": module.title, "text": heading["title"]})
            for event in math["events"]:
                if event["kind"] == "heading":
                    current_heading = event["title"]
                    exercise = re.match(r"^Exercise\s+(\d+\.\d+(?:\([ivxlcdm]+\))?)(?=[:.\s]|$)",
                                        current_heading, re.IGNORECASE)
                    if exercise:
                        current_exercise = {"number": exercise.group(1).lower(), "heading": current_heading,
                                            "id": event["id"], "path": module.path, "visible_statement_count": 0,
                                            "solutions": [], "closed_by_default": True}
                        self.exercises.append(current_exercise)
                        module_exercises.append(current_exercise)
                elif event["kind"] == "statement" and current_exercise is not None:
                    current_exercise["visible_statement_count"] += 1
                elif event["kind"] == "proof":
                    proof = event["proof"]
                    proof["heading"] = proof["heading"] or current_heading
                    proof_record = {key: value for key, value in proof.items() if key != "text"}
                    proof_record.update({"path": module.path, "context": narrative_id})
                    if proof["kind"] == "Solution" and current_exercise is not None:
                        proof_record["exercise"] = current_exercise["number"]
                        current_exercise["solutions"].append(proof["id"])
                    self.proofs.append(proof_record)
                    module_proofs.append(proof_record)
                    self.search.append({"id": proof["id"], "title": proof["summary"] + " · " + proof["heading"],
                                        "kind": proof["kind"], "section": module.title, "text": proof["text"]})
            self.search.append({"id": narrative_id, "title": headings[0]["title"] if headings else module.title,
                                "kind": "Narrative", "section": module.title, "text": math["visible_text"]})
        if group:
            group_index += 1
            pieces.append(self.render_group(module, group, group_index))
        source_id = module.anchor + "-source"
        self.files[module.anchor] = {"filename": Path(module.path).name, "path": module.path, "source": module.source}
        pieces.append(f'<details class="source-details" id="{source_id}"><summary>Complete Lean source · {html.escape(Path(module.path).name)}</summary>'
                      f'<div class="source-actions"><button type="button" data-download="{module.anchor}">Download .lean</button>'
                      f'<button type="button" data-copy="{source_id}">Copy complete source</button></div>'
                      + self.code_panel(source_id, module.source, module.path) + '</details></section>')
        spans_report = [{"kind": span.kind, "start": span.start, "end": span.end,
                         "bytes": len(module.source[span.start:span.end].encode("utf-8"))} for span in module.spans]
        covered_bytes = sum(row["bytes"] for row in spans_report)
        declaration_report = []
        for decl in module.declarations:
            code = module.source[decl.start:decl.end]
            declaration_report.append({"name": decl.qualified_name, "kind": decl.kind, "anchor": decl.anchor,
                                       "private": decl.is_private, "start": decl.start, "end": decl.end,
                                       "line": line_number(module.source, decl.start),
                                       "metadata_comments": len(decl.docs),
                                       "exact_code_sha256": hashlib.sha256(code.encode("utf-8")).hexdigest()})
        self.reports.append({"path": module.path, "title": module.title, "kind": module.kind, "anchor": module.anchor,
                             "source_sha256": module.sha256, "source_bytes": len(module.source.encode("utf-8")),
                             "covered_bytes": covered_bytes, "source_characters": len(module.source),
                             "covered_characters": sum(span.end - span.start for span in module.spans),
                             "coverage_exact": covered_bytes == len(module.source.encode("utf-8")),
                             "narrative_blocks": narrative_index, "narrative_word_count": narrative_words,
                             "visible_narrative_word_count": visible_words,
                             "folded_proof_word_count": narrative_words - visible_words,
                             "proofs": module_proofs, "exercises": module_exercises,
                             "narrative_math": math_counts, "declarations": declaration_report, "spans": spans_report})
        return "".join(pieces)

    def render_body(self) -> str:
        pieces = []
        main_number = appendix_number = 0
        seen_appendix = False
        for module in self.modules:
            if module.kind == "appendix":
                appendix_number += 1
                if not seen_appendix:
                    pieces.append('<div class="appendix-divider"><p class="chapter-eyebrow">Foundational appendix</p></div>')
                    seen_appendix = True
                pieces.append(self.render_module(module, main_number, appendix_number))
            else:
                main_number += 1
                pieces.append(self.render_module(module, main_number, None))
        return "".join(pieces)

    def render_toc(self) -> str:
        parts = ['<ul class="toc-list">']
        appendix_seen = False
        for item in self.toc:
            if item["appendix"] and not appendix_seen:
                parts.append('<li class="toc-section-label">Foundational appendix</li>')
                appendix_seen = True
            cls = "" if item["module"] else "toc-sub" if item["level"] <= 3 else "toc-sub toc-deep"
            number = f'<span class="toc-number">{html.escape(item["number"])}</span>' if item["module"] else ""
            parts.append(f'<li class="{cls}"><a href="#{item["id"]}">{number}{html.escape(item["title"])}</a></li>')
        parts.append('</ul>')
        return "".join(parts)


def embedded_katex_css() -> str:
    path = ASSETS / "katex" / "katex.min.css"
    text = path.read_text(encoding="utf-8")

    def replace_src(match):
        urls = re.findall(r"url\((?:[\"']?)([^)\"']+)(?:[\"']?)\)", match.group(0))
        font = next((url for url in urls if url.endswith(".woff2")), None)
        if font is None:
            raise RenderError("A KaTeX font face lacks its offline WOFF2 font")
        data = base64.b64encode((path.parent / font).read_bytes()).decode("ascii")
        return 'src:url(data:font/woff2;base64,' + data + ') format("woff2");'

    text = re.sub(r"src:[^;]+;", replace_src, text)
    if re.search(r"url\((?!data:)", text):
        raise RenderError("KaTeX CSS retains a non-embedded resource")
    return text


def embedded_katex_js() -> str:
    source = (ASSETS / "katex" / "katex.min.js").read_text(encoding="utf-8")
    return re.sub(r"</script", r"<\\/script", source, flags=re.I)


def safe_json(value: Any) -> str:
    # A script-data block must not be terminated by a literal source string.
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026").replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")


def load_manifest(path: Path, project_root: Path = PROJECT_ROOT) -> tuple[dict, list[ParsedModule]]:
    manifest = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(manifest.get("title"), str) or not manifest["title"].strip():
        raise RenderError("Manifest needs a nonempty title")
    if not isinstance(manifest.get("modules"), list) or not manifest["modules"]:
        raise RenderError("Manifest needs an ordered, nonempty modules array")
    expected_exercises = manifest.get("expected_exercises", [])
    if (not isinstance(expected_exercises, list) or
        any(not isinstance(number, str) or not re.fullmatch(r"\d+\.\d+(?:\([ivxlcdm]+\))?", number) for number in expected_exercises) or
        len(expected_exercises) != len(set(expected_exercises))):
        raise RenderError("expected_exercises must contain distinct chapter.exercise or chapter.exercise(roman-part) strings")
    modules, seen, names = [], set(), set()
    for item in manifest["modules"]:
        if not isinstance(item, dict) or not isinstance(item.get("path"), str) or not isinstance(item.get("title"), str):
            raise RenderError("Each module needs path and title strings")
        relative = Path(item["path"])
        resolved = (project_root / relative).resolve()
        if relative.is_absolute() or not resolved.is_relative_to(project_root.resolve()) or resolved.suffix != ".lean":
            raise RenderError(f"Manifest module must be a .lean file inside the project: {relative}")
        if item["path"] in seen:
            raise RenderError(f"Repeated manifest module: {relative}")
        seen.add(item["path"])
        if not resolved.is_file():
            raise RenderError(f"Manifest module is missing: {relative}")
        source = resolved.read_bytes().decode("utf-8")
        module = parse_module(relative.as_posix(), item["title"], source, item.get("kind", "main"))
        for decl in module.declarations:
            if decl.is_public_math:
                if decl.qualified_name in names:
                    raise RenderError(f"Duplicate public declaration anchor: {decl.qualified_name}")
                names.add(decl.qualified_name)
        modules.append(module)
    return manifest, modules


def chapter_page(path: Path) -> str:
    match = CHAPTER_MANIFEST.fullmatch(path.name)
    return f"Chapter{int(match[1]):02d}.html" if match else ""


def dependency_report() -> dict:
    manifest = ASSETS / "dependencies.json"
    if not manifest.exists():
        raise RenderError("Vendored dependency manifest is missing")
    report = json.loads(manifest.read_text(encoding="utf-8"))
    for item in report["files"]:
        path = ASSETS / item["path"]
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != item["sha256"]:
            raise RenderError(f"Vendored dependency checksum mismatch: {item['path']}")
    return {"vendored_checksums_verified": True, "Markdown": markdown.__version__,
            "python-markdown-math": "0.8", "KaTeX": "0.16.11", "Pygments": pygments.__version__,
            "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest()}


def render_chapter_lemma_index(renderer: BookRenderer) -> str:
    entries = sorted(
        (entry for entry in renderer.references.lemmas.values() if entry.target.page == renderer.page),
        key=lambda entry: entry.name.casefold(),
    )
    links = []
    for entry in entries:
        href = entry.target.href(renderer.page)
        preview = renderer.references.lemma_attribute(href, renderer.page)
        short_name = entry.name.split(".", 2)[-1]
        labels = renderer.references.numbered_lemma_labels.get(entry.target.anchor, [])
        label = (f'<span class="chapter-lemma-number">{html.escape(" / ".join(labels))}</span> '
                 if labels else "")
        links.append(f'<li><a href="{html.escape(href)}"{preview}>{label}{html.escape(short_name)}</a></li>')
    return f"""<details class="chapter-lemma-index" id="chapter-lemma-index" open>
  <summary>Chapter lemma index</summary>
  <div class="chapter-lemma-controls">
    <label class="sr-only" for="chapter-lemma-filter">Filter chapter lemmas</label>
    <input class="search-input" id="chapter-lemma-filter" type="search" placeholder="Find a lemma in this chapter"
      autocomplete="off" spellcheck="false" aria-controls="chapter-lemma-matches" hidden>
    <span class="chapter-lemma-count" id="chapter-lemma-count" role="status">{len(entries)} statements</span>
  </div>
  <ul id="chapter-lemma-matches" aria-label="Chapter lemmas">{"".join(links)}</ul>
</details>"""


def make_html(manifest: dict, renderer: BookRenderer, body: str) -> str:
    title = html.escape(manifest["title"])
    subtitle = html.escape(manifest.get("subtitle", ""))
    chapter = html.escape(str(manifest.get("chapter", "")))
    css = (ASSETS / "reader.css").read_text(encoding="utf-8")
    css += "\n" + HtmlFormatter(style="friendly").get_style_defs(".code-pane")
    katex_css = embedded_katex_css()
    katex_js = embedded_katex_js()
    js = (ASSETS / "reader.js").read_text(encoding="utf-8")
    data = safe_json({"code": renderer.code, "files": renderer.files, "search": renderer.search,
                      "expectedMathCount": sum(item["source_expression_count"] for item in renderer.math_reports),
                      "proofCount": len(renderer.proofs),
                      "solutionCount": sum(proof["kind"] == "Solution" for proof in renderer.proofs)})
    chapter_lemma_index = render_chapter_lemma_index(renderer)
    previews = safe_json(renderer.references.lemma_previews(renderer.page))
    license_text = "\n\n".join(path.read_text(encoding="utf-8") for path in sorted((ASSETS / "licenses").glob("*")))
    license_text += "\n\nKaTeX:\n" + (ASSETS / "katex" / "LICENSE").read_text(encoding="utf-8")
    # License text is inert JSON data rather than an HTML comment that a source
    # license could accidentally terminate.
    licenses = safe_json(license_text)
    return f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="generator" content="Formal Arithmetic literate Lean renderer {RENDERER_VERSION}">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; font-src data:; img-src data:; connect-src 'none'; base-uri 'none'; form-action 'none'">
<title>{title} — Chapter {chapter} · {BOOK_TITLE}</title>
<style>{katex_css}</style>
<style>{css}</style>
</head>
<body>
<a class="skip-link" href="#main-content">Skip to the chapter</a>
<header class="reader-toolbar"><div class="toolbar-inner"><nav class="book-navigation" aria-label="Book navigation"><a href="index.html" class="brand">{BOOK_TITLE}</a><a href="{LEMMA_INDEX_PAGE}" class="lemma-index-link">Full lemma index</a></nav><div class="toolbar-actions"><button type="button" id="expand-formal">Open formal layer</button><button type="button" id="collapse-formal">Read prose</button><button type="button" id="print-prose" class="print-button">Print prose</button></div></div></header>
<div class="book-layout">
<aside class="sidebar"><details class="contents-panel" id="contents-panel" open><summary>Contents and search</summary><div class="contents-inner"><p class="contents-title">In this chapter</p><label for="chapter-search" class="search-label">Find in the full text</label><div class="search-wrap"><input id="chapter-search" class="search-input" type="search" placeholder="A topic, theorem, or Lean name" autocomplete="off" spellcheck="false" aria-controls="search-results" aria-describedby="search-hint"></div><p class="search-hint" id="search-hint">Search prose, proof notes, and Lean. Press / to focus.</p><p id="search-status" class="search-status" role="status" aria-live="polite"></p><div id="search-navigation" class="search-nav" hidden><button id="previous-result" type="button" aria-label="Previous search result">Previous</button><button id="next-result" type="button" aria-label="Next search result">Next</button></div><ul id="search-results" class="search-results" aria-label="Search results"></ul><nav aria-label="Chapter contents">{renderer.render_toc()}</nav></div></details></aside>
<main class="book-main" id="main-content">
<header class="chapter-navigation" id="chapter-navigation">
  <h1 class="book-title"><span class="chapter-eyebrow">Chapter {chapter}</span> {title}</h1>
  {chapter_lemma_index}
</header>
<p class="book-subtitle">{subtitle}</p><noscript><p class="no-js-note">The prose and Lean disclosures work without JavaScript. Enable JavaScript for typeset mathematics, search, and copy buttons.</p></noscript>{body}<footer class="reader-footer">The Lean source is the primary text. Formal statements and proofs can be opened where they occur; every source file is available intact.</footer></main>
</div>
<div id="toast" class="toast" role="status" aria-live="polite"></div>
<script id="reader-data" type="application/json">{data}</script>
<script id="lemma-previews" type="application/json">{previews}</script>
<script id="dependency-licenses" type="application/json">{licenses}</script>
<script>{katex_js}</script>
<script>{js}</script>
</body>
</html>
'''


def build(manifest_path: Path, output: Path, check: bool = False, strict: bool = False,
          audit_path: Path | None = None, project_root: Path = PROJECT_ROOT,
          loaded: tuple[dict, list[ParsedModule]] | None = None, references: ReferenceIndex | None = None) -> dict:
    dependencies = dependency_report()
    manifest, modules = loaded if loaded is not None else load_manifest(manifest_path, project_root)
    page = f"Chapter{int(manifest['chapter']):02d}.html" if references is not None else chapter_page(manifest_path)
    book = project_root / "book"
    if references is None and page and manifest_path.resolve().parent == book.resolve():
        pages = [(chapter_page(path), modules if path.resolve() == manifest_path.resolve()
                  else load_manifest(path, project_root)[1])
                 for path in sorted(book.glob("chapter*.json")) if chapter_page(path)]
        references = ReferenceIndex(pages, load_numbered_lemma_overrides(project_root))
    renderer = BookRenderer(modules, references, page)
    body = renderer.render_body()
    public = [decl.qualified_name for module in modules for decl in module.declarations if decl.is_public_math]
    private = [decl.qualified_name for module in modules for decl in module.declarations if decl.is_private]
    missing_metadata = [decl.qualified_name for module in modules for decl in module.declarations
                        if decl.is_public_math and not decl.docs]
    comparison: dict = {"status": "not_requested"}
    if audit_path and audit_path.exists():
        audit = json.loads(audit_path.read_text(encoding="utf-8"))
        expected = {entry["name"] for entry in audit.get("declarations", [])}
        actual = set(public)
        comparison = {"status": "passed" if expected == actual and audit.get("status") == "passed" else "failed",
                      "audit_status": audit.get("status"), "audit_declaration_count": len(expected),
                      "missing_from_reader": sorted(expected - actual), "reader_only": sorted(actual - expected)}
        if strict and comparison["status"] != "passed":
            raise RenderError("Reader declarations do not match the passed compiled audit: " + json.dumps(comparison))
    else:
        if audit_path:
            comparison = {"status": "unavailable", "path": str(audit_path)}
        if strict:
            raise RenderError("Strict mode requires the requested compiled audit report")
    if strict and missing_metadata:
        raise RenderError("Public declarations missing attached metadata: " + ", ".join(missing_metadata))
    expected_exercises = manifest.get("expected_exercises", [])
    observed_exercises = [entry["number"] for entry in renderer.exercises]
    exercise_coverage = {"status": "not_requested" if not expected_exercises else "passed",
                         "expected": expected_exercises, "observed": observed_exercises,
                         "missing": sorted(set(expected_exercises) - set(observed_exercises)),
                         "unexpected": sorted(set(observed_exercises) - set(expected_exercises)) if expected_exercises else [],
                         "duplicates": sorted({number for number in observed_exercises if observed_exercises.count(number) > 1}),
                         "missing_visible_statement": [entry["number"] for entry in renderer.exercises if not entry["visible_statement_count"]],
                         "missing_collapsed_solution": [entry["number"] for entry in renderer.exercises if not entry["solutions"]],
                         "exercises": renderer.exercises}
    exercise_errors = any(exercise_coverage[key] for key in ("missing", "unexpected", "duplicates", "missing_visible_statement", "missing_collapsed_solution"))
    if expected_exercises and exercise_errors:
        exercise_coverage["status"] = "failed"
        if strict:
            raise RenderError("Exercise statement/solution coverage failed: " + json.dumps(exercise_coverage))
    math_coverage = {"status": "passed", "all_source_math_accounted": True,
                     "scope": "Every rendered narrative and attached declaration-metadata Markdown comment; code and escaped/HTML literals are classified separately",
                     "source_expression_count": sum(item["source_expression_count"] for item in renderer.math_reports),
                     "rendered_expression_count": sum(item["rendered_expression_count"] for item in renderer.math_reports),
                     "source_dollar_accounting": {key: sum(item["source_dollar_accounting"][key] for item in renderer.math_reports)
                                                   for key in ("source", "math", "code", "html", "escaped")},
                     "contexts": renderer.math_reports}
    all_source_dollars = sum(module.source.count("$") for module in modules)
    markdown_dollars = math_coverage["source_dollar_accounting"]["source"]
    literal_source_dollars = sum(module.source[span.start:span.end].count("$") for module in modules
                                 for span in module.spans if span.kind not in {"narrative", "metadata"})
    if all_source_dollars != markdown_dollars + literal_source_dollars:
        raise RenderError("Whole-source dollar accounting does not match interpreted Markdown plus literal source")
    math_coverage["whole_source_dollar_accounting"] = {
        "source": all_source_dollars, "rendered_markdown": markdown_dollars,
        "lean_source_or_plain_comments": literal_source_dollars, "exact": True,
    }
    report = {"status": "passed", "renderer_version": RENDERER_VERSION,
              "manifest": str(manifest_path.relative_to(project_root)) if manifest_path.is_relative_to(project_root) else manifest_path.name,
              "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
              "html_generated": not check, "module_count": len(modules),
              "narrative_word_count": sum(item["narrative_word_count"] for item in renderer.reports),
              "visible_narrative_word_count": sum(item["visible_narrative_word_count"] for item in renderer.reports),
              "folded_proof_word_count": sum(item["folded_proof_word_count"] for item in renderer.reports),
              "word_count_method": "All narrative Unicode word tokens, excluding mathematical spans, code, and declaration metadata; default-visible text and folded proof text are also counted separately",
              "narrative_block_count": sum(item["narrative_blocks"] for item in renderer.reports),
              "formal_group_count": renderer.group_count,
              "proof_disclosure_count": len(renderer.proofs),
              "solution_disclosure_count": sum(proof["kind"] == "Solution" for proof in renderer.proofs),
              "proof_disclosures": renderer.proofs, "exercise_coverage": exercise_coverage,
              "public_declaration_count": len(public), "private_declaration_count": len(private),
              "public_declarations": public, "private_declarations": private,
              "missing_attached_metadata": missing_metadata,
              "source_coverage_exact": all(item["coverage_exact"] for item in renderer.reports),
              "source_bytes": sum(item["source_bytes"] for item in renderer.reports),
              "covered_bytes": sum(item["covered_bytes"] for item in renderer.reports),
              "source_accounting": "Contiguous, nonoverlapping spans reconstruct every source character exactly; complete original files and exact declaration spans are embedded for copy/download",
              "math_validation": "Complete TeX spans are protected before Markdown/HTML parsing; every source delimiter is accounted for and each exact expression must survive once; browser diagnostics additionally verify KaTeX errors and expected counts",
              "math_coverage": math_coverage,
              "compiled_audit_comparison": comparison, "dependencies": dependencies, "modules": renderer.reports}
    if not check:
        html_text = make_html(manifest, renderer, body)
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(html_text.encode("utf-8"))
        report["html_bytes"] = len(html_text.encode("utf-8"))
        report["html_sha256"] = hashlib.sha256(html_text.encode("utf-8")).hexdigest()
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--report", help="Default: output filename with .render-report.json suffix")
    parser.add_argument("--check", action="store_true", help="Validate and report source coverage without writing HTML")
    parser.add_argument("--strict", action="store_true", help="Require declaration metadata and agreement with the compiled audit")
    parser.add_argument("--audit-report", help="Chapter-specific compiled audit view")
    args = parser.parse_args(argv)
    manifest = (PROJECT_ROOT / args.manifest).resolve()
    output = (PROJECT_ROOT / args.output).resolve()
    report_path = (PROJECT_ROOT / args.report).resolve() if args.report else output.with_suffix(".render-report.json")
    try:
        report = build(manifest, output, args.check, args.strict,
                       (PROJECT_ROOT / args.audit_report).resolve() if args.audit_report else None)
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    except (RenderError, OSError, UnicodeError, json.JSONDecodeError) as exc:
        print("Textbook rendering failed: " + str(exc), file=sys.stderr)
        return 1
    action = "Checked" if args.check else "Rendered"
    print(f"{action} {report['module_count']} modules: {report['public_declaration_count']} public declarations, "
          f"{report['private_declaration_count']} private helpers, {report['narrative_word_count']:,} narrative words.")
    print(f"Exact source coverage: {report['covered_bytes']:,}/{report['source_bytes']:,} UTF-8 bytes.")
    print(f"Report: {report_path}")
    if not args.check:
        print(f"HTML: {output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
