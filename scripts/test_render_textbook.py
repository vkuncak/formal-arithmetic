#!/usr/bin/env python3
"""Meaningful lexer, source-preservation, Markdown, and security tests.

Run: python3 -m unittest discover -s scripts -p test_render_textbook.py -v
No Lean package build or network access is performed.
"""
from __future__ import annotations

from html.parser import HTMLParser
import json
from pathlib import Path
import re
import tempfile
import unittest
from urllib.parse import unquote, urlsplit

import render_textbook as reader


class DataScript(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=False)
        self.active = False
        self.parts = []
        self.scripts = []
        self.external_resources = []
        self.ids = []
        self.links = []
        self.copy_keys = []
        self.preview_parts = []
        self.lemma_links = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            self.ids.append(attrs["id"])
        if tag == "a" and "href" in attrs:
            self.links.append(attrs["href"])
            if "data-lemma" in attrs:
                self.lemma_links.append((attrs["href"], attrs["data-lemma"]))
        if "data-copy" in attrs:
            self.copy_keys.append(attrs["data-copy"])
        if tag == "script":
            self.scripts.append(attrs)
            self.active = attrs.get("id")
        if tag in {"script", "img", "iframe", "link"}:
            for key in {"src", "href"}:
                if key in attrs:
                    self.external_resources.append(attrs[key])

    def handle_endtag(self, tag):
        if tag == "script":
            self.active = False

    def handle_data(self, data):
        if self.active == "reader-data":
            self.parts.append(data)
        if self.active == "lemma-previews":
            self.preview_parts.append(data)


class LexerTests(unittest.TestCase):
    def parse(self, text):
        return reader.parse_module("Jech/Test.lean", "Test chapter", text)

    def test_nested_comments_do_not_create_narrative(self):
        text = '''/- Ordinary /-! not narrative -/ /-- not metadata -/ -/
/-! Real narrative. -/
/-- A documented declaration. -/
def one : Nat := 1
'''
        module = self.parse(text)
        self.assertEqual(sum(t.kind == "narrative" for t in module.tokens), 1)
        self.assertEqual(len(module.declarations), 1)
        self.assertEqual(len(module.declarations[0].docs), 1)

    def test_proof_free_statements_preserve_exact_multiline_lean(self):
        header = '''@[simp] theorem exact (h : (let s := ":="; s) = ":=") :
    let n := 3
    n = 3 /- := in comment -/'''
        module = self.parse(header + ''' := by
  rfl

theorem structured : SomeStructure where
  witness := proof
''')
        self.assertEqual(reader.lean_statement(module, module.declarations[0]), header)
        self.assertEqual(reader.lean_statement(module, module.declarations[1]),
                         "theorem structured : SomeStructure")

    def test_lemma_metadata_uses_one_explicit_statement(self):
        module = self.parse('''namespace Test
/-- **Source:** Example. **Statement.** Preserve $x$ and the literal `**Proof:**`.
**Proof idea:** Do not include the proof. -/
theorem described : True := by trivial
/-- **Source:** Example. **Proof:** Explanation only. -/
theorem missing : True := by trivial
/-- **Statement:** First. **Natural-language statement:** Second. -/
theorem ambiguous : True := by trivial
/-- **Definition:** A theorem documented using the definition label. -/
theorem described_as_definition : True := by trivial
private theorem helper : True := by trivial
end Test
''')
        index = reader.ReferenceIndex([("Chapter01.html", [module])])
        described = index.lemmas["decl-Test.described"]
        self.assertEqual(described.statement, "Preserve $x$ and the literal `**Proof:**`.")
        self.assertIn('data-tex="x"', described.statement_html)
        self.assertIn("<code>**Proof:**</code>", described.statement_html)
        for name in ("missing", "ambiguous"):
            self.assertIsNone(index.lemmas[f"decl-Test.{name}"].statement)
            self.assertEqual(index.lemmas[f"decl-Test.{name}"].lean, f"theorem {name} : True")
        self.assertEqual(index.lemmas["decl-Test.described_as_definition"].statement,
                         "A theorem documented using the definition label.")
        self.assertNotIn("decl-Test.helper", index.lemmas)

    def test_apostrophes_and_character_literals(self):
        text = '''namespace Test
/-- A name ending in apostrophe. -/
def foo' (x' : Nat) : Nat := x'
/-- A character. -/
def apostrophe : Char := '\\''
/-- Another character. -/
def character : Char := 'x'
end Test
'''
        module = self.parse(text)
        self.assertEqual([d.qualified_name for d in module.declarations], ["Test.foo'", "Test.apostrophe", "Test.character"])
        self.assertEqual(sum(t.kind == "character" for t in module.tokens), 2)

    def test_strings_with_comment_markers_and_interpolation(self):
        text = r'''/-! Real narrative. -/
/-- Ordinary string. -/
def first := "escaped \" /-! fake -/ /-- fake -/"
/-- Raw string. -/
def second := r##" /-! fake -/ " -/ "##
/-- Nested expression inside an interpolated string. -/
def third := s!"{{literal}} {(fun x => "/-- fake -/") 1}"
'''
        module = self.parse(text)
        self.assertEqual(sum(t.kind == "narrative" for t in module.tokens), 1)
        self.assertEqual(len(module.declarations), 3)

    def test_formula_constructor_docs_stay_in_inductive_code(self):
        text = '''namespace Jech
/-- Formula metadata. -/
inductive Formula where
  /-- Constructor documentation. -/
  | atom : Formula
  /-- Second constructor documentation. -/
  | neg : Formula → Formula

/-! Now a separate theorem. -/
/-- Theorem metadata. -/
theorem simple : True := by
  trivial
end Jech
'''
        module = self.parse(text)
        self.assertEqual([d.qualified_name for d in module.declarations], ["Jech.Formula", "Jech.simple"])
        formula = module.declarations[0]
        self.assertEqual(len(formula.docs), 1)
        self.assertIn("Constructor documentation", text[formula.start:formula.end])
        self.assertIn("| neg", text[formula.start:formula.end])
        self.assertEqual(sum(s.kind == "metadata" for s in module.spans), 2)

    def test_attributes_and_comments_do_not_detach_metadata(self):
        text = '''namespace Test
/-- Metadata. -/
-- A regular intervening comment.
@[simp]
noncomputable def identity (x : Nat) := x
end Test
'''
        module = self.parse(text)
        decl = module.declarations[0]
        self.assertEqual(decl.qualified_name, "Test.identity")
        self.assertEqual(len(decl.docs), 1)
        self.assertTrue(text[decl.start:decl.end].startswith("@[simp]"))

    def test_trailing_non_declaration_code_is_preserved(self):
        text = '''namespace Test
/-- Proof metadata. -/
theorem one : True := by
  have x : String := "namespace Fake /-! fake -/"
  trivial
end Test
#check Test.one
-- A trailing source comment.
'''
        module = self.parse(text)
        self.assertEqual("".join(text[s.start:s.end] for s in module.spans), text)
        tail = "".join(text[s.start:s.end] for s in module.spans if s.kind == "context")
        self.assertIn("#check Test.one", tail)
        self.assertIn("A trailing source comment", tail)
        self.assertNotIn("end Test", text[module.declarations[0].start:module.declarations[0].end])

    def test_private_helpers_retained_and_anchors_stable(self):
        first = '''namespace Test
private def helper (x : Nat) := x
/-- A public theorem. -/
theorem one : True := True.intro
end Test
'''
        second = "/-! More prose before the same code. -/\n" + first
        a, b = self.parse(first), self.parse(second)
        self.assertTrue(a.declarations[0].is_private)
        self.assertEqual([d.anchor for d in a.declarations], [d.anchor for d in b.declarations])

    def test_unicode_crlf_reconstruction(self):
        text = "/-! Unicode ∈ ⊆ and Zürich. -/\r\n/-- Metadata. -/\r\ndef α : Nat := 0\r\n"
        module = self.parse(text)
        reconstructed = "".join(text[s.start:s.end] for s in module.spans)
        self.assertEqual(reconstructed.encode("utf-8"), text.encode("utf-8"))
        self.assertEqual(module.declarations[0].name, "α")

    def test_quoted_identifiers_do_not_contain_comment_tokens(self):
        source = 'namespace «A /-! B»\n/-- Metadata. -/\ndef «quoted /-- name» : Nat := 1\nend «A /-! B»\n'
        module = self.parse(source)
        self.assertEqual(len(module.declarations), 1)
        self.assertEqual(module.declarations[0].qualified_name, 'A /-! B.quoted /-- name')
        self.assertEqual(sum(token.kind == 'narrative' for token in module.tokens), 0)
        self.assertEqual(len(module.declarations[0].docs), 1)

    def test_unterminated_constructs_fail_explicitly(self):
        for text in ["/-! unfinished", 'def s := "unfinished', 'def r := r##"unfinished']:
            with self.subTest(text=text), self.assertRaises(reader.RenderError):
                self.parse(text)


class MarkdownTests(unittest.TestCase):
    def test_math_preserves_latex_and_escapes_html(self):
        rendered, _, _, counts = reader.render_markdown(
            r"Inline $x_{n+1} < y$ and display:" + "\n\n" + r"$$\sum_{i=0}^{n} i = \frac{n(n+1)}{2}$$", "test")
        self.assertEqual({key: counts[key] for key in ("inline", "display")}, {"inline": 1, "display": 1})
        self.assertIn('data-tex="x_{n+1} &lt; y"', rendered)
        self.assertIn("\\frac{n(n+1)}{2}", rendered)
        self.assertNotIn('<script', rendered)

    def test_markdown_tables_lists_and_fenced_code_use_real_parser(self):
        text = '''| Set | Property |
| --- | --- |
| $X$ | Nonempty |

- First item
- Second item

```lean
-- $not_math$ stays code
example : True := by trivial
```
'''
        rendered, _, _, counts = reader.render_markdown(text, "test")
        self.assertIn("<table>", rendered)
        self.assertIn("<ul>", rendered)
        self.assertIn("<pre><code", rendered)
        self.assertIn("$not_math$", rendered)
        self.assertEqual(counts["inline"], 1)

    def test_inline_code_does_not_become_math(self):
        rendered, _, _, counts = reader.render_markdown("Use `$literal$`, then $x$.", "test")
        self.assertIn("<code>$literal$</code>", rendered)
        self.assertEqual(counts["inline"], 1)

    def test_actual_set_builder_regression_and_all_comparison_characters(self):
        expressions = [r"n=\{m\in\omega:m<n\}.", r"a<b>c", r"\begin{aligned}a&<b\\c&>d\end{aligned}",
                       "A=\\{x\\in V:\n\n x<y\\text{ and }y>x\\}."]
        text = "\n\n".join("$$" + tex + "$$" for tex in expressions)
        rendered, _, _, stats = reader.render_markdown(text, "regression")
        inventory = reader.MathOutputInventory()
        inventory.feed(rendered)
        self.assertEqual([tex for _, tex in inventory.expressions], expressions)
        self.assertNotIn("$$", rendered)
        self.assertNotIn("<n", rendered)
        self.assertEqual(stats["source_expression_count"], 4)
        self.assertEqual(stats["rendered_expression_count"], 4)
        self.assertEqual(stats["source_dollar_accounting"]["math"], 16)

    def test_math_in_tables_is_reserved_before_table_and_html_parsing(self):
        text = "| Formula | Meaning |\n| --- | --- |\n| $a|b<c$ | A comparison |"
        rendered, _, _, stats = reader.render_markdown(text, "table")
        self.assertEqual(rendered.count("<td>"), 2)
        self.assertEqual(stats["expressions"][0]["tex"], "a|b<c")

    def test_literal_dollars_in_code_html_and_escapes_are_accounted(self):
        text = '''Use `$literal$` and ``$with ` backtick$``.

```lean
-- $$not_math$$ and $also_not_math$
```

    $indented_code$

<span title="$attribute$">genuine **HTML**</span>

<script>const s = "$raw_script$";</script>

Escaped \\$ costs and real $a<b$.
'''
        rendered, _, _, stats = reader.render_markdown(text, "literals")
        self.assertEqual(stats["inline"], 1)
        self.assertEqual(stats["display"], 0)
        self.assertIn('title="$attribute$"', rendered)
        self.assertIn("<strong>HTML</strong>", rendered)
        self.assertNotIn("<script>", rendered)
        accounting = stats["source_dollar_accounting"]
        self.assertEqual(accounting["source"], text.count("$"))
        self.assertEqual(accounting["source"], sum(accounting[key] for key in ("math", "code", "html", "escaped")))
        self.assertEqual(accounting["escaped"], 1)
        self.assertEqual(accounting["html"], 4)
        self.assertGreater(accounting["code"], 0)

    def test_non_dollar_delimiters_and_environment_preserve_exact_tex(self):
        text = r"Inline \(a<b\). Display \[c>d\]." + "\n\n" + r"\begin{aligned}x&<y\end{aligned}"
        _, _, _, stats = reader.render_markdown(text, "tex-delimiters")
        self.assertEqual([entry["tex"] for entry in stats["expressions"]],
                         ["a<b", "c>d", r"\begin{aligned}x&<y\end{aligned}"])
        self.assertEqual(stats["source_expression_count"], 3)

    def test_unmatched_math_and_unparsed_html_math_fail_explicitly(self):
        for text in ["$$n<q", "$a<b$ $unfinished", r"\[x<y", r"\)", '<div>$$x<y$$</div>']:
            with self.subTest(text=text), self.assertRaises(reader.RenderError):
                reader.render_markdown(text, "broken")

    def test_native_proof_panels_are_closed_markdown_and_searchable(self):
        text = '''## Exercise 1.1

**Statement.** Show $a<b$.

<details class="proof" markdown="1" open onclick="alert(1)">
<summary>Solution</summary>

Use **hiddenneedle** and $a<b<c$.

| Step | Reason |
| --- | --- |
| $a<b$ | The assumption |

</details>
'''
        rendered, _, words, stats = reader.render_markdown(text, "proof-test")
        self.assertIn('<details class="proof"', rendered)
        self.assertNotRegex(rendered, r"<details[^>]*\bopen(?:[ =>])")
        self.assertNotIn("onclick", rendered)
        self.assertNotIn('markdown="1"', rendered)
        self.assertIn("<table>", rendered)
        self.assertIn("<strong>hiddenneedle</strong>", rendered)
        self.assertEqual(len(stats["proofs"]), 1)
        self.assertEqual(stats["proofs"][0]["kind"], "Solution")
        self.assertIn("hiddenneedle", stats["proofs"][0]["text"])
        self.assertNotIn("hiddenneedle", stats["visible_text"])
        self.assertGreater(words, stats["visible_word_count"])
        self.assertEqual([event["kind"] for event in stats["events"]], ["heading", "statement", "proof"])

    def test_proof_summary_and_math_coverage_cannot_silently_disappear(self):
        with self.assertRaises(reader.RenderError):
            reader.render_markdown('<details class="proof" markdown="1">\n\nNo summary.\n\n</details>', "broken-proof")
        with self.assertRaises(reader.RenderError):
            reader.render_markdown('<span data-tex="untracked">untracked</span>', "untracked-math")
        with self.assertRaises(reader.RenderError):
            reader.render_markdown('<details class="proof">\n<summary>Solution</summary>\n\nUnparsed prose.\n\n</details>', "unindexed-proof")

    def test_raw_html_and_javascript_links_are_inert(self):
        text = '<script>alert(1)</script>\n\n<img src="https://bad.example/a" onerror="alert(1)">\n\n[bad](javascript:alert(1))'
        rendered, _, _, _ = reader.render_markdown(text, "test")
        self.assertNotIn("<script>", rendered)
        self.assertNotIn("<img ", rendered)
        self.assertNotIn('href="javascript:', rendered)
        self.assertIn("&lt;script&gt;", rendered)

    def test_heading_ids_are_unique_and_deterministic(self):
        ids = {}
        _, a, _, _ = reader.render_markdown("## A heading", "module", ids)
        _, b, _, _ = reader.render_markdown("## A heading", "module", ids)
        _, c, _, _ = reader.render_markdown("## A heading", "module", {})
        self.assertNotEqual(a[0]["id"], b[0]["id"])
        self.assertEqual(a[0]["id"], c[0]["id"])

    def test_metadata_fields_get_separate_paragraphs(self):
        text = '**Source:** Test.\n**Statement:** A claim. **Proof idea.** It follows. **Formalization.** Exact code.'
        rendered, _, _, _ = reader.render_markdown(text, 'metadata', collect=False)
        self.assertEqual(rendered.count('<p>'), 4)
        self.assertIn('<strong>Formalization.</strong>', rendered)
        prose, _, _, _ = reader.render_markdown(text, 'prose', collect=True)
        self.assertEqual(prose.count('<p>'), 1)

    def test_word_count_excludes_code_math_and_metadata(self):
        _, _, count, _ = reader.render_markdown("These are four words. $a+b$ `ignored code words`", "test")
        self.assertEqual(count, 4)


class BookTests(unittest.TestCase):
    def setUp(self):
        tmp_parent = reader.PROJECT_ROOT / "tmp" / "renderer-tests"
        tmp_parent.mkdir(parents=True, exist_ok=True)
        self.tmp = tempfile.TemporaryDirectory(dir=tmp_parent)
        self.root = Path(self.tmp.name)
        (self.root / "book").mkdir()
        (self.root / "Jech").mkdir()
        self.source = '''namespace Test
/-! Continuous prose with $x < y$.

| Item | Meaning |
| --- | --- |
| $x$ | A set |
-/
/-- **Source:** Test. **Statement:** A string. **Proof:** Definition.
**Formalization:** Escaping is tested. -/
def first : String := "</script><img src=x onerror=alert(1)>"
private def helper : Nat := 0
/-- **Source:** Test. **Statement:** True. **Proof:** Introduction.
**Formalization:** A tiny proof. -/
theorem good : True := by trivial
end Test
#check Test.good
'''
        (self.root / "Jech/Test.lean").write_bytes(self.source.encode("utf-8"))
        self.manifest = {"title": "Test <book>", "subtitle": "Readable prose", "chapter": "1",
                         "modules": [{"path": "Jech/Test.lean", "title": "A test section"}]}
        self.path = self.root / "book/test.json"
        self.path.write_text(json.dumps(self.manifest))

    def tearDown(self):
        self.tmp.cleanup()

    def test_book_contains_exact_sources_and_declarations(self):
        output = self.root / "book/test.html"
        report = reader.build(self.path, output, project_root=self.root)
        self.assertTrue(report["source_coverage_exact"])
        self.assertEqual(report["source_bytes"], len(self.source.encode("utf-8")))
        self.assertEqual(report["public_declaration_count"], 2)
        self.assertEqual(report["private_declaration_count"], 1)
        parser = DataScript()
        parser.feed(output.read_text())
        data = json.loads("".join(parser.parts))
        self.assertEqual(next(iter(data["files"].values()))["source"], self.source)
        module = reader.parse_module("Jech/Test.lean", "Test", self.source)
        for decl in module.declarations:
            self.assertEqual(data["code"][decl.anchor + "-code"], self.source[decl.start:decl.end])
        self.assertFalse(parser.external_resources)
        self.assertEqual(len(parser.scripts), 5)
        self.assertIn("\\u003c/script\\u003e", output.read_text())

    def test_identical_input_produces_identical_html(self):
        a, b = self.root / "a.html", self.root / "b.html"
        ra = reader.build(self.path, a, project_root=self.root)
        rb = reader.build(self.path, b, project_root=self.root)
        self.assertEqual(ra["html_sha256"], rb["html_sha256"])
        self.assertEqual(a.read_bytes(), b.read_bytes())

    def test_public_anchors_are_exact_names_and_attributes_are_escaped(self):
        source = '''namespace Test
/-! Read the [checked statement](#decl-Test.good). -/
/-- A named theorem. -/
theorem good : True := by trivial
/-- A quoted identifier. -/
def «quote"&name» : Nat := 1
end Test
'''
        module = reader.parse_module("Jech/Test.lean", "A test", source)
        self.assertEqual([d.anchor for d in module.declarations],
                         ["decl-Test.good", 'decl-Test.quote"&name'])
        renderer = reader.BookRenderer([module])
        body = renderer.render_body()
        parser = DataScript()
        parser.feed(body)
        self.assertIn("#decl-Test.good", parser.links)
        self.assertIn("decl-Test.good", parser.ids)
        self.assertIn('decl-Test.quote"&name', parser.ids)
        self.assertIn('decl-Test.quote"&name-code', parser.copy_keys)
        self.assertIn('id="decl-Test.quote&quot;&amp;name"', body)

    def test_chapter_build_links_numbered_results_and_lean_names(self):
        (self.root / "Jech/Test.lean").write_text(r'''namespace Test
/-!
## Definition 1.1 — an example

See Lemma 2.1(i), Definition 1.1, and Theorem 9.99.
See `Next.«définition»`, `exported`, `duplicate`, and `helper`.
See [the checked definition](#decl-Next.exported) and [Lemma 2.1(i)](https://example.com).
The variable `X` is distinct from `Next.X`.

`Lemma 2.1(i)` is an example of reference syntax. $\text{Lemma 2.1(i)}$ is TeX.

```lean
exported
```
-/
def duplicate := 1
def via_other := Next.exported
def quoted_mention := "Next.exported" -- Next.exported
end Test
''', encoding="utf-8")
        (self.root / "Jech/Next.lean").write_text('''namespace Next
/-!
**Lemma 2.1(i).** An example.

See Definition 1.1 and `Next.exported`.
-/
def «définition» := 1
def exported := 1
def X := 1
def duplicate := 1
private def helper := 1
end Next
''', encoding="utf-8")
        outputs = {}
        for chapter, module in ((1, "Test"), (2, "Next")):
            manifest = self.root / "book" / f"chapter{chapter:02d}.json"
            spec = {**self.manifest, "chapter": str(chapter),
                    "modules": [{"path": f"Jech/{module}.lean", "title": module}]}
            manifest.write_text(json.dumps(spec), encoding="utf-8")
        for chapter in (1, 2):
            page = f"Chapter{chapter:02d}.html"
            manifest = self.root / "book" / f"chapter{chapter:02d}.json"
            output = self.root / "book" / page
            reader.build(manifest, output, project_root=self.root)
            contents = output.read_text(encoding="utf-8")
            parser = DataScript()
            parser.feed(contents)
            outputs[page] = contents, parser

        first, first_parser = outputs["Chapter01.html"]
        second, _ = outputs["Chapter02.html"]
        self.assertRegex(first, r'<a href="Chapter02\.html#result-[^"]+">Lemma 2\.1\(i\)</a>')
        self.assertRegex(first, r'<a href="#result-[^"]+">Definition 1\.1</a>')
        self.assertRegex(second, r'<a href="Chapter01\.html#result-[^"]+">Definition 1\.1</a>')
        self.assertIn('<code><a href="Chapter02.html#decl-Next.exported">exported</a></code>', first)
        self.assertIn('<a href="Chapter02.html#decl-Next.exported">the checked definition</a>', first)
        self.assertEqual(first_parser.links.count('Chapter02.html#decl-Next.exported'), 3)
        self.assertIn('The variable <code>X</code> is distinct from', first)
        self.assertIn('<code><a href="Chapter02.html#decl-Next.X">Next.X</a></code>', first)
        self.assertIn('<a href="https://example.com">Lemma 2.1(i)</a>', first)
        self.assertIn('<code>duplicate</code>, and <code>helper</code>', first)
        self.assertIn('<code>Lemma 2.1(i)</code>', first)
        self.assertIn('<pre><code class="language-lean">exported\n</code></pre>', first)
        self.assertNotIn('>Theorem 9.99</a>', first)
        self.assertIn('Chapter02.html#decl-Next.d%C3%A9finition', first_parser.links)
        for page, (_, parser) in outputs.items():
            for link in parser.links:
                path = urlsplit(link)
                if not path.scheme and path.path not in {"index.html", reader.LEMMA_INDEX_PAGE}:
                    ids = outputs[path.path or page][1].ids
                    self.assertEqual(ids.count(unquote(path.fragment)), 1, link)

    def test_lemma_previews_keep_direct_and_numbered_cross_chapter_links(self):
        source = reader.parse_module("Jech/Here.lean", "Here", '''namespace Here
/-! See Lemma 2.1, `There.same`, `same`, and [the checked result](#decl-There.same).
See [an external mention](https://example.com/#decl-There.same).
<a href="#decl-Here.same" data-lemma="forged">the local result</a> -/
/-- **Statement:** A local result. -/
theorem same : True := by trivial
theorem uses : True := There.same
end Here
''')
        target = reader.parse_module("Jech/There.lean", "There", '''namespace There
/-! **Lemma 2.1.** The result. -/
/-- **Source:** Jech, Lemma 2.1, auxiliary step.
**Statement:** Only part of the result. -/
theorem helper : True := by trivial
/-- **Source:** Jech, Lemma 2.1. **Statement:** A **statement**, with $x$.
**Proof:** Should never enter the preview. -/
theorem same : True := by trivial
end There
''')
        references = reader.ReferenceIndex([("Chapter01.html", [source]), ("Chapter02.html", [target])])
        renderer = reader.BookRenderer([source], references, "Chapter01.html")
        body = renderer.render_body()
        book = reader.make_html({"title": "Here", "chapter": "1"}, renderer, body)
        parsed = DataScript()
        parsed.feed(book)
        direct = "Chapter02.html#decl-There.same"
        self.assertEqual(parsed.lemma_links.count((direct, "There.same")), 3)
        numbered = next(href for href in parsed.links if href.startswith("Chapter02.html#result-"))
        self.assertIn((numbered, "There.same"), parsed.lemma_links)
        self.assertIn(("#decl-Here.same", "Here.same"), parsed.lemma_links)
        self.assertNotIn("forged", {name for _, name in parsed.lemma_links})
        self.assertIn("<code>same</code>", body)
        previews = json.loads("".join(parsed.preview_parts))
        self.assertEqual(set(previews), {"Here.same", "Here.uses", "There.same"})
        self.assertEqual(previews["There.same"]["statement"], "A **statement**, with $x$.")
        self.assertEqual(previews["There.same"]["lean"], "theorem same : True")
        self.assertIn("<strong>statement</strong>", previews["There.same"]["statementHtml"])
        self.assertIn('data-tex="x"', previews["There.same"]["statementHtml"])
        self.assertNotIn("Should never enter", json.dumps(previews))

    def test_compound_numbered_preview_preserves_original_prose_href(self):
        source = reader.parse_module("Jech/Here.lean", "Here", "/-! See Lemma 2.2. -/")
        target = reader.parse_module("Jech/There.lean", "There", '''namespace There
/-! **Lemma 2.2.** This result has two parts. -/
/-- **Source:** Jech, Lemma 2.2, first part. **Statement:** The first part. -/
theorem first : True := by trivial
/-- **Source:** Jech, Lemma 2.2, second part. **Statement:** The second part. -/
theorem second : True := by trivial
end There
''')
        page = "Chapter01.html"
        pages = [(page, [source]), ("Chapter02.html", [target])]
        bare = reader.ReferenceIndex(pages)
        href = bare.result_href("Lemma 2.2", page)
        self.assertTrue(href.startswith("Chapter02.html#result-"))
        self.assertEqual(bare.lemma_attribute(href, page), "")
        path = self.root / "book" / reader.NUMBERED_LEMMA_OVERRIDES
        path.write_text(json.dumps({"Lemma 2.2": ["There.first", "There.second"]}), encoding="utf-8")
        references = reader.ReferenceIndex(pages, reader.load_numbered_lemma_overrides(self.root))
        body = reader.BookRenderer([source], references, page).render_body()
        self.assertIn(f'<a href="{href}" data-lemma="numbered:Lemma 2.2">Lemma 2.2</a>', body)
        self.assertEqual(references.numbered_lemma_labels["decl-There.first"], ["Lemma 2.2"])
        preview = references.lemma_previews(page)["numbered:Lemma 2.2"]
        self.assertIn("<p>The first part.</p>", preview["statementHtml"])
        self.assertIn("<p>The second part.</p>", preview["statementHtml"])
        self.assertEqual(preview["lean"], "theorem first : True\n\ntheorem second : True")
        with self.assertRaisesRegex(reader.RenderError, "Unknown numbered lemma for Lemma 2.2"):
            reader.ReferenceIndex(pages, {"Lemma 2.2": ["There.unknown"]})

    def test_check_mode_writes_no_html(self):
        output = self.root / "book/no.html"
        report = reader.build(self.path, output, check=True, project_root=self.root)
        self.assertFalse(output.exists())
        self.assertFalse(report["html_generated"])

    def test_manifest_rejects_duplicate_and_external_files(self):
        for bad in [{**self.manifest, "modules": self.manifest["modules"] * 2},
                    {**self.manifest, "modules": [{"path": "../outside.lean", "title": "No"}]}]:
            self.path.write_text(json.dumps(bad))
            with self.assertRaises(reader.RenderError):
                reader.load_manifest(self.path, self.root)

    def test_strict_comparison_rejects_missing_decl(self):
        audit = self.root / "audit.json"
        audit.write_text(json.dumps({"status": "passed", "declarations": [{"name": "Test.missing"}]}))
        with self.assertRaises(reader.RenderError):
            reader.build(self.path, self.root / "test.html", strict=True, audit_path=audit, project_root=self.root)

    def test_dependencies_and_fonts_are_offline(self):
        dependencies = reader.dependency_report()
        self.assertTrue(dependencies["vendored_checksums_verified"])
        css = reader.embedded_katex_css()
        self.assertIn("data:font/woff2;base64,", css)
        self.assertNotRegex(css, r"url\((?!data:)")

    def test_exercises_and_solutions_across_narrative_blocks_are_indexed(self):
        source = self.source + '''
/-!
## Exercise 1.1: a test

**Statement.** Prove the displayed claim.
-/
#check Test.good
/-!
### Part (a)

<details class="proof" markdown="1">
<summary>Solution</summary>

The hiddenneedle follows from $a<b$.

</details>
-/
'''
        (self.root / "Jech/Test.lean").write_text(source)
        self.manifest["expected_exercises"] = ["1.1"]
        self.path.write_text(json.dumps(self.manifest))
        output = self.root / "proofs.html"
        report = reader.build(self.path, output, project_root=self.root)
        self.assertEqual(report["exercise_coverage"]["status"], "passed")
        self.assertEqual(report["proof_disclosure_count"], 1)
        self.assertEqual(report["solution_disclosure_count"], 1)
        self.assertEqual(report["proof_disclosures"][0]["exercise"], "1.1")
        parser = DataScript()
        parser.feed(output.read_text())
        data = json.loads("".join(parser.parts))
        matches = [item for item in data["search"] if "hiddenneedle" in item["text"]]
        self.assertEqual(len(matches), 1)
        self.assertEqual(matches[0]["kind"], "Solution")
        self.assertIn(matches[0]["id"], parser.ids)
        self.assertEqual(next(iter(data["files"].values()))["source"], source)

    def test_strict_exercise_coverage_rejects_missing_statement_or_solution(self):
        audit = self.root / "audit.json"
        audit.write_text(json.dumps({"status": "passed", "declarations": [{"name": "Test.first"}, {"name": "Test.good"}]}))
        self.manifest["expected_exercises"] = ["1.1"]
        self.path.write_text(json.dumps(self.manifest))
        examples = ["## Exercise 1.1\n\n**Statement.** A claim.",
                    '## Exercise 1.1\n\n<details class="proof" markdown="1">\n<summary>Solution</summary>\n\n**Statement.** Hidden statements do not count.\n\n</details>',
                    "No exercise heading here."]
        for narrative in examples:
            (self.root / "Jech/Test.lean").write_text(self.source + "\n/-!\n" + narrative + "\n-/\n")
            with self.subTest(narrative=narrative), self.assertRaises(reader.RenderError):
                reader.build(self.path, self.root / "invalid.html", strict=True, audit_path=audit, project_root=self.root)

    def test_exercise_subparts_cannot_count_as_whole_exercise(self):
        audit = self.root / "audit.json"
        audit.write_text(json.dumps({"status": "passed", "declarations": [
            {"name": "Test.first"}, {"name": "Test.good"}]}))
        source = self.source
        for part in ("i", "ii"):
            source += '\n/-!\n## Exercise 2.8(' + part + '''): one part

**Statement.** Prove this part.

<details class="proof" markdown="1">
<summary>Solution</summary>

Its argument.

</details>
-/
'''
        (self.root / "Jech/Test.lean").write_text(source)
        self.manifest["expected_exercises"] = ["2.8(i)", "2.8(ii)"]
        self.path.write_text(json.dumps(self.manifest))
        report = reader.build(self.path, self.root / "parts.html", strict=True,
                              audit_path=audit, project_root=self.root)
        self.assertEqual(report["exercise_coverage"]["observed"], ["2.8(i)", "2.8(ii)"])
        self.assertEqual(report["exercise_coverage"]["status"], "passed")
        self.assertEqual([p["exercise"] for p in report["proof_disclosures"]],
                         ["2.8(i)", "2.8(ii)"])
        self.manifest["expected_exercises"] = ["2.8"]
        self.path.write_text(json.dumps(self.manifest))
        with self.assertRaises(reader.RenderError):
            reader.build(self.path, self.root / "whole.html", strict=True,
                         audit_path=audit, project_root=self.root)


class ActualChapterTests(unittest.TestCase):
    def test_corollary_2_5_proof_previews_the_full_lemma_2_4(self):
        manifest = reader.PROJECT_ROOT / "book/chapter02.json"
        if not manifest.exists():
            self.skipTest("Full chapter not present in this checkout")
        _, modules = reader.load_manifest(manifest)
        page = reader.chapter_page(manifest)
        # This match comes from the theorem's direct source citation, without an override.
        renderer = reader.BookRenderer(modules, page=page)
        body = renderer.render_body()
        name = "Jech.Chapter02.increasing_ge_self"
        href = renderer.references.result_href("Lemma 2.4", page)
        self.assertTrue(href.startswith("#result-"))
        self.assertIn(f'Apply <a href="{href}" data-lemma="{name}">Lemma 2.4</a> to an automorphism', body)
        preview = renderer.references.lemma_previews(page)[name]
        self.assertIn("Each member of a well-order is equal to or below its image", preview["statement"])
        self.assertIn(": x = value f x ∨ r x (value f x)", preview["lean"])
        self.assertNotIn(":= by", preview["lean"])

    def test_every_actual_markdown_math_delimiter_preserves_its_payload(self):
        manifest = reader.PROJECT_ROOT / "book/chapter01.json"
        if not manifest.exists():
            self.skipTest("Full chapter not present in this checkout")
        _, modules = reader.load_manifest(manifest)
        dollar_pattern = re.compile(r"(?<!\\)(\$\$|\$)(.+?)(?<!\\)\1(?!\$)", re.DOTALL)
        markdown_dollars = code_dollars = 0
        for module in modules:
            for index, span in enumerate(module.spans):
                if span.kind not in {"narrative", "metadata"}:
                    code_dollars += module.source[span.start:span.end].count("$")
                    continue
                text = reader.comment_body(module.source, span)
                markdown_dollars += text.count("$")
                with self.subTest(module=module.path, span=index):
                    rendered, _, _, stats = reader.render_markdown(text, module.anchor, collect=span.kind == "narrative",
                                                                  context_id=f"{module.anchor}-{index}")
                    inventory = reader.MathOutputInventory()
                    inventory.feed(rendered)
                    # This independent check is deliberately scoped to the actual
                    # chapter, whose interpreted comments use only $ and $$ and
                    # currently contain no escaped/code/HTML literal dollars.
                    expected = [match.group(2) for match in dollar_pattern.finditer(text)]
                    self.assertEqual([tex for _, tex in inventory.expressions], expected)
                    self.assertEqual(sum(2 * len(match.group(1)) for match in dollar_pattern.finditer(text)), text.count("$"))
                    self.assertEqual(stats["source_expression_count"], len(expected))
                    self.assertEqual(stats["rendered_expression_count"], len(expected))
        self.assertEqual(markdown_dollars + code_dollars, sum(module.source.count("$") for module in modules))

    def test_all_fifteen_exercises_have_visible_statements_and_folded_solutions(self):
        manifest = reader.PROJECT_ROOT / "book/chapter01.json"
        if not manifest.exists():
            self.skipTest("Full chapter not present in this checkout")
        specification, modules = reader.load_manifest(manifest)
        renderer = reader.BookRenderer(modules)
        body = renderer.render_body()
        self.assertEqual(set(specification["expected_exercises"]), {f"1.{number}" for number in range(1, 16)})
        self.assertEqual(sorted(entry["number"] for entry in renderer.exercises), sorted(specification["expected_exercises"]))
        self.assertTrue(all(entry["visible_statement_count"] and entry["solutions"] for entry in renderer.exercises))
        self.assertTrue(all(entry["closed_by_default"] for entry in renderer.proofs))
        self.assertNotRegex(body, r'<details[^>]*class="proof"[^>]*\bopen(?:[ =>])')

    def test_authored_russell_link_resolves_to_exact_declaration(self):
        manifest = reader.PROJECT_ROOT / "book/chapter01.json"
        if not manifest.exists():
            self.skipTest("Full chapter not present in this checkout")
        _, modules = reader.load_manifest(manifest)
        body = reader.BookRenderer(modules).render_body()
        parser = DataScript()
        parser.feed(body)
        target = "decl-Jech.Chapter01.russell_no_set"
        self.assertIn("#" + target, parser.links)
        self.assertEqual(parser.ids.count(target), 1)
        self.assertTrue(all(link[1:] in parser.ids for link in parser.links if link.startswith("#")))

    def test_all_actual_public_declarations_and_source_bytes(self):
        manifest = reader.PROJECT_ROOT / "book/chapter01.json"
        audit_path = reader.PROJECT_ROOT / "verification/audit-report.json"
        if not manifest.exists() or not audit_path.exists():
            self.skipTest("Full chapter and compiled audit not present in this checkout")
        _, modules = reader.load_manifest(manifest)
        public = {d.qualified_name for module in modules for d in module.declarations if not d.is_private}
        expected = {d["name"] for d in json.loads(audit_path.read_text())["declarations"]}
        self.assertEqual(public, expected)
        for module in modules:
            reconstructed = "".join(module.source[s.start:s.end] for s in module.spans)
            self.assertEqual(reconstructed.encode(), module.source.encode())
            for decl in module.declarations:
                if not decl.is_private:
                    self.assertTrue(decl.docs, decl.qualified_name)


if __name__ == "__main__":
    unittest.main(verbosity=2)
