#!/usr/bin/env python3
"""Check the pinned, byte-identical vendored ConLeche mathematical sources."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
VENDOR = ROOT / 'vendor' / 'con-leche'
PIN = 'f619b39396be03e2a51ee96aa9ff20f9df6f3b78'
metadata = json.loads((VENDOR / 'UPSTREAM.json').read_text())
assert metadata['commit'] == PIN, 'Unexpected upstream revision'
assert metadata['lean_toolchain'] == (ROOT / 'lean-toolchain').read_text().strip()
modules = {}
for entry in metadata['source_files']:
    path = VENDOR / entry['path']
    data = path.read_bytes()
    assert len(data) == entry['bytes'], f"Changed upstream file size: {entry['path']}"
    assert hashlib.sha256(data).hexdigest() == entry['sha256'], f"Changed upstream source: {entry['path']}"
    modules[entry['path'][:-5].replace('/', '.')] = data.decode()
for module, source in modules.items():
    for dependency in re.findall(r'^(?:public )?import (ConLeche\.[A-Za-z0-9_.]+)', source, re.M):
        assert dependency in modules, f'Incomplete dependency closure: {module} imports {dependency}'
assert hashlib.sha256((VENDOR / 'LICENSE').read_bytes()).hexdigest() == metadata['license_sha256']
actual = {p.relative_to(VENDOR).as_posix() for p in (VENDOR / 'ConLeche').rglob('*.lean')}
expected = {entry['path'] for entry in metadata['source_files']} | {'ConLeche/SetTheory.lean'}
assert actual == expected, 'Unlisted vendored mathematical source'
print(f'Upstream integrity passed: {len(modules)} unchanged modules at {PIN}; import closure and license verified.')
