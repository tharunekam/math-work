#!/usr/bin/env python3
"""Bind the accepted sealed-memory transport to the actual row763 artifact."""
import ast, hashlib, json, re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT.parent / 'row765/publication/authenticate_in_memory.py'
pins = json.loads((ROOT / 'publication/actual-run-pins.json').read_text())
assert pins['run_id'] == 49283135598 and pins['job_id'] == 151630824879
assert pins['workflow_commit'] == '8a95e2db4a4b54c1aa452caeaf20dfd7c49f26b1'
assert pins['source_commit'] == '6a3db19f70d860def7684ef3c69124f129d000bc'
for key in ['workflow_commit', 'source_commit', 'evidence_commit']:
    assert re.fullmatch('[0-9a-f]{40}', pins[key])
for key in ['outer_sha256', 'archive_sha256']:
    assert re.fullmatch('[0-9a-f]{64}', pins[key])
for key in ['artifact_id', 'outer_bytes', 'archive_bytes']:
    assert type(pins[key]) is int and pins[key] > 0
raw = OLD.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '5fb6b06e9dba107040a280a5cb72d831bab19e3b85a1fd3ca676e631eeca1bfd'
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
assert reader_sha == 'e9ccd71be298bd5bbd64694e3eb3927f40d6115488473ffd2469a574bab734c1'
assign('READER_SHA', reader_sha)
assign('TAR_SUFFIX', 'verification/erdos1052/session-026b/row763/runs/49283135598-1/row763-complete.tar.gz')
for old, new in [("output = ROOT / 'runs/49277660567-1'", "output = ROOT / 'runs/49283135598-1'"),
                 ("'row765-native-49277660567'", "'row763-native-49283135598'")]:
    assert source.count(old) == 1
    source = source.replace(old, new)
assert 'row765' not in source and '49277660567' not in source
compile(source, 'authenticate_in_memory.py', 'exec')
output = ROOT / 'publication/authenticate_in_memory.py'
output.write_text(source)
report = {'status': 'PARAMETER_ONLY_TRANSPORT_PREPARED_NOT_EXECUTED', 'baseline_sha256': hashlib.sha256(raw).hexdigest(),
          'pins': pins, 'wrapper': {'bytes': len(source.encode()), 'sha256': hashlib.sha256(source.encode()).hexdigest(),
                                  'git_blob': hashlib.sha1(b'blob ' + str(len(source.encode())).encode() + b'\0' + source.encode()).hexdigest()},
          'reader_sha256': reader_sha, 'native_gate_changed': False, 'artifact_download_performed': False}
(ROOT / 'publication/transport-preparation.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
