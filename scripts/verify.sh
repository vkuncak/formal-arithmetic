#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
jech_lake_command="${JECH_LAKE:-lake}"
mkdir -p verification
python3 scripts/check_upstream.py
"$jech_lake_command" env lean --version > verification/lean-version.txt
"$jech_lake_command" --version > verification/lake-version.txt
"$jech_lake_command" build 2>&1 | tee verification/build.log
# Re-run the audit entry point explicitly: a cached Lake build alone does not
# regenerate a report removed by a user or a packaging step.
"$jech_lake_command" env lean -DwarningAsError=true Jech/Chapter01/Audit.lean > verification/axioms.log 2>&1
python3 scripts/source_audit.py --entry Jech.Chapter01.Audit --title "Chapter 1 verification report"
"$jech_lake_command" env lean -DwarningAsError=true Jech/Audit.lean > verification/overall-axioms.log 2>&1
python3 scripts/source_audit.py --report verification/overall-audit-report.json --title "Overall development verification report"
python3 - <<'PY'
from pathlib import Path
import datetime, hashlib, json
root = Path('.')
files = [root/'lakefile.lean', root/'lake-manifest.json', root/'lean-toolchain']
files += sorted((root/'scripts').glob('*.py')) + sorted((root/'scripts').glob('*.sh'))
files += [root/'Jech/Foundations/AxiomAudit.lean', root/'Jech/Audit.lean']
report = json.loads((root/'verification/overall-audit-report.json').read_text())
chapter1 = json.loads((root/'verification/audit-report.json').read_text())
fragment = json.loads((root/'verification/finite-fragment-audit.json').read_text())
assert report['status'] == 'passed'
assert chapter1['status'] == 'passed'
assert fragment['status'] == 'passed'
assert not fragment['bootstrap_exceptions']
assert all(not item['forbidden_dependencies'] for item in fragment['roots'])
receipt = {
  'status': 'passed',
  'completed_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
  'commands': ['python3 scripts/check_upstream.py', 'lake build', 'lake env lean -DwarningAsError=true Jech/Chapter01/Audit.lean', 'python3 scripts/source_audit.py --entry Jech.Chapter01.Audit', 'lake env lean -DwarningAsError=true Jech/Audit.lean', 'python3 scripts/source_audit.py --report verification/overall-audit-report.json'],
  'scope': 'All implemented Jech mathematics; unfinished textbook scope is recorded separately in book/progress.json',
  'overall_audit_report': 'verification/overall-audit-report.json',
  'finite_fragment_audit_report': 'verification/finite-fragment-audit.json',
  'finite_fragment_audit_sha256': hashlib.sha256((root/'verification/finite-fragment-audit.json').read_bytes()).hexdigest(),
  'finite_fragment_checked_roots': [item['name'] for item in fragment['roots']],
  'chapter01_declaration_count': chapter1['declaration_count'],
  'lean': (root/'verification/lean-version.txt').read_text().strip(),
  'lake': (root/'verification/lake-version.txt').read_text().strip(),
  'upstream_commit': json.loads((root/'vendor/con-leche/UPSTREAM.json').read_text())['commit'],
  'declaration_count': report['declaration_count'],
  'public_source_declaration_count': report['source_audit']['mathematical_source_declaration_count'],
  'kernel_axioms': report['kernel_axioms'],
  'universe_paths_outside_bootstrap': report['universe_paths_outside_bootstrap'],
  'build_config_and_auditor_sha256': {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
}
(root/'verification/receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('Verification complete. See verification/receipt.json and verification/audit-report.md.')
PY
