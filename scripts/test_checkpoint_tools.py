"""Targeted regression checks for checkpoint scope and stale-evidence rejection."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import create_checkpoint
import render_chapters
import render_textbook
import source_audit


class CheckpointTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        for name in ("book", "verification", "Jech/Chapter01", "Jech/Chapter02"):
            (self.root / name).mkdir(parents=True, exist_ok=True)
        self.relative = "Jech/Chapter01/Example.lean"
        self.source = '''namespace Jech.Chapter01
/-! ## A checked example

The statement is visible; its formal proof can be opened on demand.
-/
/-- **Source:** Test fixture. **Statement:** True holds.
**Proof:** Introduction. **Formalization:** A fixture for inventory checks. -/
theorem example : True := by trivial
end Jech.Chapter01
'''
        (self.root / self.relative).write_text(self.source)
        self.manifest = {"title": "Example", "chapter": "1", "subtitle": "A completed fixture",
                         "modules": [{"path": self.relative, "title": "Example"}]}
        (self.root / "book/chapter01.json").write_text(json.dumps(self.manifest))
        self.progress = {"target_chapters": [1, 2], "chapters": [
            {"chapter": 1, "title": "Example", "status": "completed", "manifest": "book/chapter01.json",
             "summary": "The single fixture statement is implemented.", "completed_items": ["fixture"], "pending_items": []},
            {"chapter": 2, "title": "Later", "status": "pending", "completed_items": [], "pending_items": ["all"]}]}
        self.progress_path = self.root / "book/progress.json"
        self.progress_path.write_text(json.dumps(self.progress))
        self.audit = {"status": "passed", "compiled_audit_status": "passed", "declaration_count": 1,
                      "declarations": [{"name": "Jech.Chapter01.example"}],
                      "source_audit": {"status": "passed", "source_sha256": {
                          self.relative: hashlib.sha256(self.source.encode()).hexdigest()}}}
        self.audit_path = self.root / "verification/overall-audit-report.json"
        self.audit_path.write_text(json.dumps(self.audit))

    def tearDown(self):
        self.temp.cleanup()

    def test_reader_covers_compiled_names_and_preserves_pending_status(self):
        result = render_chapters.render_all(self.progress_path, self.audit_path, self.root / "book", root=self.root)
        self.assertTrue(result["all_compiled_declarations_in_readers"])
        self.assertEqual(result["compiled_declaration_count"], 1)
        book_index = (self.root / "book/index.html").read_text()
        self.assertIn('class="status pending"', book_index)
        self.assertIn(f'<h1>{render_textbook.BOOK_TITLE}</h1>', book_index)
        self.assertIn('href="lemma-index.html"', book_index)
        self.assertEqual(result["lemma_index"]["count"], 1)
        lemma_index = (self.root / "book/lemma-index.html").read_text()
        self.assertIn('id="decl-Jech.Chapter01.example"', lemma_index)
        self.assertIn('href="Chapter01.html#decl-Jech.Chapter01.example"', lemma_index)
        self.assertIn('<p>True holds.</p>', lemma_index)
        self.assertIn('<pre><code>theorem example : True</code></pre>', lemma_index)
        self.assertNotIn(':= by trivial', lemma_index)
        chapter = (self.root / "book/Chapter01.html").read_text()
        self.assertIn('href="index.html" class="brand"', chapter)
        self.assertIn('href="lemma-index.html" class="lemma-index-link"', chapter)
        self.assertIn('<header class="chapter-navigation" id="chapter-navigation">', chapter)
        self.assertIn('<h1 class="book-title"><span class="chapter-eyebrow">Chapter 1</span>', chapter)
        self.assertIn('<details class="chapter-lemma-index" id="chapter-lemma-index" open>', chapter)
        self.assertIn('aria-controls="chapter-lemma-matches"', chapter)
        self.assertIn('href="#decl-Jech.Chapter01.example" data-lemma="Jech.Chapter01.example"', chapter)
        view = json.loads((self.root / "verification/chapter-views/chapter01.json").read_text())
        self.assertEqual(view["parent_audit_sha256"], hashlib.sha256(self.audit_path.read_bytes()).hexdigest())

    def test_completed_status_rejects_pending_items(self):
        self.progress["chapters"][0]["pending_items"] = ["unfinished"]
        self.progress_path.write_text(json.dumps(self.progress))
        with self.assertRaisesRegex(render_textbook.RenderError, "marked completed"):
            render_chapters.load_progress(self.progress_path, self.root)

    def test_changed_source_cannot_reuse_old_compiled_report(self):
        (self.root / self.relative).write_text(self.source + "\n-- changed after compilation\n")
        with self.assertRaisesRegex(render_textbook.RenderError, "changed since compilation"):
            render_chapters.validate_compiled_report(self.audit, self.root)

    def test_added_source_cannot_reuse_old_compiled_report(self):
        (self.root / "Jech/Chapter02/Uncompiled.lean").write_text("-- A new source file is not in the previous compiled audit.\n")
        with self.assertRaisesRegex(render_textbook.RenderError, "inventory changed since compilation"):
            render_chapters.validate_compiled_report(self.audit, self.root)

    def test_omitted_compiled_declaration_cannot_disappear_from_readers(self):
        self.audit["declarations"].append({"name": "Jech.Chapter01.omitted"})
        self.audit["declaration_count"] = 2
        self.audit_path.write_text(json.dumps(self.audit))
        with self.assertRaisesRegex(render_textbook.RenderError, "do not cover"):
            render_chapters.render_all(self.progress_path, self.audit_path, self.root / "book", root=self.root)

    def test_incomplete_reader_requires_visible_checkpoint_subtitle(self):
        row = self.progress["chapters"][0]
        row["status"] = "in_progress"
        row["pending_items"] = ["unfinished"]
        self.progress_path.write_text(json.dumps(self.progress))
        with self.assertRaisesRegex(render_textbook.RenderError, "visible subtitle"):
            render_chapters.render_all(self.progress_path, self.audit_path, self.root / "book", root=self.root)

    def test_source_change_during_checkpoint_and_cache_packaging(self):
        (self.root / "Jech/.lake").mkdir()
        (self.root / "Jech/.lake/cached.olean").write_bytes(b"cache")
        before = create_checkpoint.input_snapshot(self.root)
        self.assertFalse(any(".lake" in name for name in before))
        (self.root / self.relative).write_text(self.source + "\n")
        with self.assertRaisesRegex(ValueError, "changed during checkpoint"):
            create_checkpoint.assert_unchanged(before, create_checkpoint.input_snapshot(self.root))

    def test_chapter_source_audit_uses_only_its_import_closure(self):
        (self.root / "Jech.lean").write_text("import Jech.Chapter01.Example\nimport Jech.Chapter02.Later\n")
        (self.root / "Jech/Chapter02/Later.lean").write_text('''namespace Jech.Chapter02
/-- **Source:** Fixture. **Statement:** True. **Proof:** Introduction. **Formalization:** Fixture. -/
theorem later : True := by trivial
end Jech.Chapter02
''')
        old_root = source_audit.ROOT
        try:
            source_audit.ROOT = self.root
            chapter = source_audit.inspect_sources("Jech.Chapter01.Example")
            overall = source_audit.inspect_sources()
        finally:
            source_audit.ROOT = old_root
        self.assertEqual(chapter["status"], "passed")
        self.assertEqual([row["name"] for row in chapter["declarations"]], ["Jech.Chapter01.example"])
        self.assertEqual(overall["mathematical_source_declaration_count"], 2)

    def test_joint_import_audit_rejects_reused_public_name(self):
        duplicate = "Jech/Chapter02/Duplicate.lean"
        (self.root / duplicate).write_text(self.source)
        (self.root / "Jech.lean").write_text(
            "import Jech.Chapter01.Example\nimport Jech.Chapter02.Duplicate\n")
        old_root = source_audit.ROOT
        try:
            source_audit.ROOT = self.root
            individual = source_audit.inspect_sources("Jech.Chapter01.Example")
            combined = source_audit.inspect_sources("Jech")
        finally:
            source_audit.ROOT = old_root
        self.assertEqual(individual["status"], "passed")
        self.assertEqual(combined["status"], "failed")
        self.assertEqual(combined["mathematical_source_declaration_count"], 2)
        self.assertEqual(combined["unique_mathematical_source_declaration_count"], 1)
        collision, = combined["duplicate_public_declarations"]
        self.assertEqual(collision["name"], "Jech.Chapter01.example")
        self.assertEqual({collision["first"]["file"], collision["duplicate"]["file"]},
                         {self.relative, duplicate})
        self.assertTrue(any("duplicate public declaration" in x for x in combined["failures"]))

    def test_distinct_namespaces_and_repeated_private_helpers_remain_valid(self):
        private = "\nnamespace Jech.Shared\nprivate theorem helper : True := by trivial\nend Jech.Shared\n"
        (self.root / self.relative).write_text(self.source + private)
        (self.root / "Jech/Chapter02/Other.lean").write_text(
            self.source.replace("Jech.Chapter01", "Jech.Chapter02") + private)
        old_root = source_audit.ROOT
        try:
            source_audit.ROOT = self.root
            report = source_audit.inspect_sources()
        finally:
            source_audit.ROOT = old_root
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["duplicate_public_declarations"], [])
        self.assertEqual(report["unique_mathematical_source_declaration_count"], 2)


if __name__ == "__main__":
    unittest.main()
