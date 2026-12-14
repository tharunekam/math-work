#!/usr/bin/env python3
"""Bind the accepted sealed-memory transport to one actual row765 artifact."""
import ast, hashlib, json, re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT.parent / 'row764/publication/authenticate_in_memory.py'
pins = json.loads((ROOT / 'publication/actual-run-pins.json').read_text())
assert pins['run_id'] == 49277660567 and pins['job_id'] == 151611956684
assert pins['workflow_commit'] == '2ba1e51cc184a2efa8ecc9ab2a267b3e158d532d'
assert pins['source_commit'] == 'afc4b5c6548fec0c3ce819de850e7b0b280c6b59'
for key in ['workflow_commit', 'source_commit', 'evidence_commit']:
    assert re.fullmatch('[0-9a-f]{40}', pins[key])
for key in ['outer_sha256', 'archive_sha256']:
    assert re.fullmatch('[0-9a-f]{64}', pins[key])
for key in ['artifact_id', 'outer_bytes', 'archive_bytes']:
    assert type(pins[key]) is int and pins[key] > 0
raw = OLD.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '981b7f28dcccb95e9c64937a3d6f652420cede9de509ddf3dadeadcb59878c0e'
source = raw.decode()

def assign(name, value):
    global source
    matches = [node for node in ast.parse(source).body if isinstance(node, ast.Assign) and len(node.targets) == 1
               and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name]
    assert len(matches) == 1, name
    node = matches[0]
    lines = source.splitlines(keepends=True)
    lines[node.lineno - 1:node.end_lineno] = [name + ' = ' + repr(value) + '\n']
    source = ''.join(lines)

for name, key in [('RUN', 'run_id'), ('JOB', 'job_id'), ('WORKFLOW', 'workflow_commit'),
                  ('SOURCE', 'source_commit'), ('EVIDENCE', 'evidence_commit'), ('ARTIFACT', 'artifact_id'),
                  ('ZIP_SIZE', 'outer_bytes'), ('ZIP_SHA', 'outer_sha256'),
                  ('TAR_SIZE', 'archive_bytes'), ('TAR_SHA', 'archive_sha256')]:
    assign(name, pins[key])
reader_sha = hashlib.sha256((ROOT / 'authentication/authenticate.py').read_bytes()).hexdigest()
assert reader_sha == '1c52d0611cf0d8fa39d673dc8f104bd2c4358752eec2cd72301433ea7d953787'
assign('READER_SHA', reader_sha)
assign('TAR_SUFFIX', 'verification/erdos1052/session-026b/row765/runs/49277660567-1/row765-complete.tar.gz')
for old, new in [("output = ROOT / 'runs/49270745870-1'", "output = ROOT / 'runs/49277660567-1'"),
                 ("'row764-native-49270745870'", "'row765-native-49277660567'")]:
    assert source.count(old) == 1
    source = source.replace(old, new)
assert 'row764' not in source and '49270745870' not in source
compile(source, 'authenticate_in_memory.py', 'exec')
output = ROOT / 'publication/authenticate_in_memory.py'
output.write_text(source)
report = {'status': 'PARAMETER_ONLY_TRANSPORT_PREPARED_NOT_EXECUTED', 'baseline_sha256': hashlib.sha256(raw).hexdigest(),
          'pins': pins, 'wrapper': {'bytes': len(source.encode()), 'sha256': hashlib.sha256(source.encode()).hexdigest(),
                                  'git_blob': hashlib.sha1(b'blob ' + str(len(source.encode())).encode() + b'\0' + source.encode()).hexdigest()},
          'reader_sha256': reader_sha, 'native_gate_changed': False, 'artifact_download_performed': False}
(ROOT / 'publication/transport-preparation.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
