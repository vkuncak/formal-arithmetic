"""Exercise the source and compiled inventory contract with a small project."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import source_audit


class SourceAuditTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.write("FormalArithmetic.lean", "import FormalArithmetic.Fixture\n")
        self.write("FormalArithmetic/Tests.lean", "import FormalArithmetic\n")
        self.write("FormalArithmetic/Audit.lean", "import Lean\nimport FormalArithmetic.Tests\n")
        self.write("lake-manifest.json", '{"packages":[]}')
        self.write("FormalArithmetic/Fixture.lean", """
namespace FormalArithmetic
/-! Nested comments /- sorry and unsafe -/ are useful in the narrative. -/
/-- **Source:** An audit regression fixture.
**Definition:** An empty witness.
**Rationale:** Values have a unique inhabitant.
**Formalization:** The phrase native_decide belongs to this docstring. -/
def witness : String := "admit"
end FormalArithmetic
""")

    def write(self, relative, data):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data, encoding="utf-8")

    def make_compile_report(self):
        return {
            "compiled_audit_status": "passed",
            "project_modules": ["FormalArithmetic", "FormalArithmetic.Fixture", "FormalArithmetic.Tests"],
            "declaration_count": 1,
            "declarations": [{
                "name": "FormalArithmetic.witness",
                "module": "FormalArithmetic.Fixture",
                "kind": "definition",
                "kernel_axioms": [],
            }],
        }

    def test_documentation_and_all_build_inputs_are_hashed(self):
        source = source_audit.inspect_sources(self.root)
        source_audit.validate_report(self.make_compile_report(), source, self.root)
        self.assertEqual(source["status"], "passed", source["failures"])
        self.assertEqual(set(source["source_sha256"]), {
            "FormalArithmetic.lean", "FormalArithmetic/Fixture.lean",
        })
        inputs = source_audit.hashes(source_audit.audited_input_files(self.root), self.root)
        self.assertIn("FormalArithmetic/Tests.lean", inputs)
        self.assertIn("FormalArithmetic/Audit.lean", inputs)
        self.assertIn("lake-manifest.json", inputs)

    def test_uncompiled_module_and_declaration_are_rejected(self):
        report = self.make_compile_report()
        report["project_modules"].remove("FormalArithmetic.Fixture")
        report["declarations"].clear()
        report["declaration_count"] = 0
        source = source_audit.inspect_sources(self.root)
        source_audit.validate_report(report, source, self.root)
        self.assertEqual(source["status"], "failed")
        self.assertTrue(any("Compiled modules differ" in e for e in source["failures"]))
        self.assertIn("Source declaration absent from compiled coverage: FormalArithmetic.witness",
                      source["failures"])

    def test_non_reader_test_sources_cannot_import_dependencies_or_use_placeholders(self):
        self.write("FormalArithmetic/Tests.lean", "import Mathlib\nexample : False := by sorry\n")
        source = source_audit.inspect_sources(self.root)
        self.assertEqual(source["status"], "failed")
        self.assertTrue(any("unexpected import Mathlib" in e for e in source["failures"]))
        self.assertTrue(any("prohibited code token sorry" in e for e in source["failures"]))

    def test_external_lake_dependencies_are_rejected(self):
        self.write("lake-manifest.json", '{"packages":[{"name":"unbundled"}]}')
        source = source_audit.inspect_sources(self.root)
        source_audit.validate_report(self.make_compile_report(), source, self.root)
        self.assertEqual(source["status"], "failed")
        self.assertTrue(any("Lake package graph" in e for e in source["failures"]))


if __name__ == "__main__":
    unittest.main()
