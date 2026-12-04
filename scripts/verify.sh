#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake_command="${FORMAL_ARITHMETIC_LAKE:-lake}"
mkdir -p verification
rm -f verification/compiled-audit-report.json verification/overall-audit-report.json \
  verification/overall-audit-report.md
"$lake_command" env lean --version > verification/lean-version.txt
"$lake_command" --version > verification/lake-version.txt
"$lake_command" build 2>&1 | tee verification/build.log
# Regenerate the audit even when Lake can reuse the entire build.
"$lake_command" env lean -DwarningAsError=true -DautoImplicit=false FormalArithmetic/Audit.lean \
  2>&1 | tee verification/axioms.log
python3 -B -I -S scripts/source_audit.py
