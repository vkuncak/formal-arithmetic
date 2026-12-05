"""Test the progress reader against small compiled-audit fixtures."""
from pathlib import Path
import json
import tempfile
import unittest

import render_chapters
from render_textbook import RenderError
from source_audit import audited_input_files, hashes, lean_source_files


class ProgressReaderTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.source = self.root / "FormalArithmetic/Add.lean"
        self.source.parent.mkdir()
        self.source.write_text(
            """namespace FormalArithmetic
/-! Adding zero leaves the input unchanged. -/
/-- **Statement.** Adding zero to a natural number leaves it unchanged. -/
theorem addZero (n : Nat) : n + 0 = n := rfl
end FormalArithmetic
""",
            encoding="utf-8",
        )
        (self.root / "FormalArithmetic.lean").write_text("import FormalArithmetic.Add\n", encoding="utf-8")
        self.toolchain = self.root / "lean-toolchain"
        self.toolchain.write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
        self.book = self.root / "book"
        self.book.mkdir()
        self.progress_path = self.book / "progress.json"
        self.audit_path = self.root / "overall-audit-report.json"
        self.output = self.root / "reader"
        self.theorem = "FormalArithmetic.addZero"
        self.progress = {
            "target_chapters": [1, 8],
            "chapters": [
                {"chapter": 1, "title": "Basic Arithmetic Functions", "status": "pending",
                 "completed_items": [], "pending_items": ["Grid truncation"]},
                {"chapter": 8, "title": "Addition", "status": "in_progress", "manifest": "book/chapter08.json",
                 "summary": "Addition in the current milestone.",
                 "completed_items": [{"title": "Adding zero", "theorems": [self.theorem]}],
                 "pending_items": ["Carry lookahead"]},
            ],
        }
        self.audit = {
            "status": "passed",
            "compiled_audit_status": "passed",
            "declaration_count": 1,
            "declarations": [{"name": self.theorem, "kind": "theorem"}],
            "audited_inputs_sha256": hashes(audited_input_files(self.root), self.root),
            "source_audit": {
                "status": "passed",
                "source_sha256": hashes(lean_source_files(self.root), self.root),
            },
        }
        self.write_json(self.book / "chapter08.json", {
            "title": "Addition", "subtitle": "In progress", "chapter": "8",
            "modules": [{"path": "FormalArithmetic/Add.lean", "title": "Adding zero"}],
        })

    def write_json(self, path: Path, value: dict):
        path.write_text(json.dumps(value), encoding="utf-8")

    def render(self):
        self.write_json(self.progress_path, self.progress)
        self.write_json(self.audit_path, self.audit)
        return render_chapters.render_all(self.progress_path, self.audit_path, self.output, self.root)

    def test_index_links_audited_theorems_and_progress(self):
        summary = self.render()
        self.assertEqual(summary["compiled_declaration_count"], 1)
        index = (self.output / "index.html").read_text(encoding="utf-8")
        chapter = (self.output / "Chapter08.html").read_text(encoding="utf-8")
        self.assertIn(f'href="Chapter08.html#decl-{self.theorem}"', index)
        self.assertIn(f'id="decl-{self.theorem}"', chapter)
        self.assertIn("Grid truncation", index)
        self.assertNotIn("Chapter01.html", index)
        self.assertNotIn('href="progress.json"', index)
        self.assertNotIn('href="chapters.render-report.json"', index)
        self.assertTrue((self.output / "progress.json").is_file())
        self.assertTrue((self.output / "lemma-index.html").is_file())

    def test_anonymous_example_is_rendered_outside_the_public_audit(self):
        source = self.source.read_text(encoding="utf-8")
        self.source.write_text(source + "\nexample : True := by trivial\n", encoding="utf-8")
        self.audit["source_audit"]["source_sha256"] = hashes(lean_source_files(self.root), self.root)
        self.audit["audited_inputs_sha256"] = hashes(audited_input_files(self.root), self.root)
        self.assertEqual(self.render()["compiled_declaration_count"], 1)
        chapter = (self.output / "Chapter08.html").read_text(encoding="utf-8")
        self.assertIn('id="decl-example-', chapter)

    def test_completed_label_requires_a_theorem_in_its_reader(self):
        self.progress["chapters"][1]["completed_items"][0]["theorems"] = ["FormalArithmetic.unknown"]
        with self.assertRaisesRegex(RenderError, r"Adding zero.*audited theorems"):
            self.render()
        self.assertFalse(self.output.exists())

    def test_reader_rejects_stale_sources_and_verification_inputs(self):
        self.source.write_text(self.source.read_text(encoding="utf-8") + "\n", encoding="utf-8")
        with self.assertRaisesRegex(RenderError, "Lean source changed"):
            self.render()
        self.audit["source_audit"]["source_sha256"] = hashes(lean_source_files(self.root), self.root)
        self.audit["audited_inputs_sha256"] = hashes(audited_input_files(self.root), self.root)
        self.toolchain.write_text("different toolchain\n", encoding="utf-8")
        with self.assertRaisesRegex(RenderError, "Audit input changed"):
            self.render()

    def test_reader_rejects_omitted_compiled_declarations(self):
        self.audit["declarations"].append({"name": "FormalArithmetic.other", "kind": "theorem"})
        self.audit["declaration_count"] = 2
        with self.assertRaisesRegex(RenderError, "do not cover.*FormalArithmetic.other"):
            self.render()
