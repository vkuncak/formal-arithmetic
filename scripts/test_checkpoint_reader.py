"""Check that reader snapshots contain exactly the freshly rendered HTML."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import checkpoint_reader as reader


class ReaderCheckpointTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.generated = self.root / "generated"
        self.snapshot = self.root / "book/html"
        self.generated.mkdir()
        self.snapshot.mkdir(parents=True)
        self.expected = {
            "index.html": b"current progress\n",
            "lemma-index.html": b"current proofs\n",
            "Chapter08.html": b"current addition\n",
        }
        self.write_pages(self.generated)

    def write_pages(self, directory):
        for name, contents in self.expected.items():
            (directory / name).write_bytes(contents)

    def test_check_identifies_missing_stale_and_extra_html(self):
        self.write_pages(self.snapshot)
        (self.snapshot / "Chapter08.html").unlink()
        (self.snapshot / "index.html").write_bytes(b"old progress\n")
        (self.snapshot / "Chapter99.html").write_bytes(b"old chapter\n")
        before = reader.html_pages(self.snapshot)

        with self.assertRaisesRegex(
            reader.RenderError, r"missing pages Chapter08\.html.*stale pages index\.html.*extra pages Chapter99\.html"
        ):
            reader.checkpoint(self.root, check=True, generated_dir=self.generated)

        self.assertEqual(reader.html_pages(self.snapshot), before)

    def test_update_replaces_only_html_after_successful_generation(self):
        (self.snapshot / "index.html").write_bytes(b"old progress\n")
        (self.snapshot / "archive").mkdir()
        (self.snapshot / "archive/old.html").write_bytes(b"old chapter\n")
        (self.snapshot / "archive/readme.md").write_bytes(b"keep\n")

        def render(_progress, _audit, output, **_options):
            self.write_pages(output)
            (output / "progress.json").write_bytes(b"{}\n")

        with patch.object(reader, "render_all", side_effect=render):
            self.assertEqual(reader.checkpoint(self.root), 3)

        self.assertEqual(reader.html_pages(self.snapshot), self.expected)
        self.assertEqual((self.snapshot / "archive/readme.md").read_bytes(), b"keep\n")
        self.assertFalse((self.snapshot / "progress.json").exists())
        self.assertEqual(reader.checkpoint(self.root, check=True, generated_dir=self.generated), 3)

    def test_render_failure_preserves_the_snapshot(self):
        (self.snapshot / "index.html").write_bytes(b"existing progress\n")
        before = reader.html_pages(self.snapshot)

        def fail(_progress, _audit, output, **_options):
            (output / "index.html").write_bytes(b"partial render\n")
            raise reader.RenderError("Missing or stale audit")

        with patch.object(reader, "render_all", side_effect=fail):
            with self.assertRaisesRegex(reader.RenderError, "stale audit"):
                reader.checkpoint(self.root)

        self.assertEqual(reader.html_pages(self.snapshot), before)
