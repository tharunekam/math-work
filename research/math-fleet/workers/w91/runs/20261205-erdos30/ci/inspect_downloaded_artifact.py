"""Validate a hosted research build against immutable source bytes and artifact metadata."""
import datetime
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import urllib.request
import zipfile

url, settings, sources = sys.argv[1:]
cfg = json.loads(settings)
if sources.startswith('@'):
    src = {}
    for part in sorted(Path(sources[1:]).glob('sources-*.json')):
        src.update(json.loads(part.read_text()))
else:
    src = json.loads(sources)
sha = lambda b: hashlib.sha256(b).hexdigest()
dest = Path('w38-receipts') / ('run-' + str(cfg['run']))
dest.mkdir(parents=True, exist_ok=True)
with urllib.request.urlopen(url, timeout=30) as response:
    raw = response.read()
assert len(raw) == cfg['bytes'] and sha(raw) == cfg['sha']
z = zipfile.ZipFile(io.BytesIO(raw))
receipt = z.read('RESEARCH_KERNEL_RECEIPT.json')
d = json.loads(receipt)
assert d['evidence_commit'] == cfg['commit'] and int(d['workflow_run_id']) == cfg['run']
assert d['formal_conjectures_pin'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert d['mathlib_pin'] == '0df444a360eaa60ab8c11dca51a86af692955474'
assert d['lean_binary_sha256'] == 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
assert d['lake_manifest_sha256'] == 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
for m, body in src.items():
    if m not in ('ResearchGuard', 'VerifiedCoreGuard'):
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|sorryAx)\b', body)
logs = {}
warnings = {}
for step in d['steps']:
    m = Path(step['source']).stem
    out = z.read(step['log'])
    logs[m] = len(out)
    (dest / step['log']).write_bytes(out)
    assert sha(out) == step['log_sha256'] and sha(src[m].encode()) == step['source_sha256']
    if step['exit_code'] != 0:
        print(m, step['exit_code'], out.decode()[:3400])
    else:
        assert sha(z.read('lib/lean/' + m + '.olean')) == step['olean_sha256']
        if out and m != 'ResearchGuard':
            warnings[m] = out.decode()
(dest / 'RESEARCH_KERNEL_RECEIPT.json').write_bytes(receipt)
success = d.get('kernel_commands_and_axiom_audit_succeeded', False)
if success:
    assert len(d['steps']) == len(src) - int('VerifiedCoreGuard' in src)
    guard = z.read('ResearchGuard.log').decode()
    reports = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", guard))
    empty = re.findall(r"'([^']+)' does not depend on any axioms", guard)
    expected = set(re.findall(r'^#print axioms (\S+)$', src['ResearchGuard'], re.M))
    assert set(reports) | set(empty) == expected and len(expected) == cfg['count']
    assert all(set(map(str.strip, axioms.split(','))) <= {'propext','Classical.choice','Quot.sound'} for axioms in reports.values())
    assert not d['missing_axiom_reports'] and not d['unexpected_axioms']
else:
    reports, empty, expected = {}, [], set()
result = dict(scope='Pinned research compiler and axiom audit; Erdos30.erdos_30 remains open.',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), run_id=cfg['run'],
    job_id=cfg['job'], artifact_id=cfg['artifact'], source_commit=d['evidence_commit'],
    zip_bytes=len(raw), zip_sha256=sha(raw), receipt_sha256=sha(receipt),
    lean_version=d['lean_version'], formal_conjectures_pin=d['formal_conjectures_pin'],
    mathlib_pin=d['mathlib_pin'], zero_exit_commands=sum(s['exit_code']==0 for s in d['steps']),
    all_compiled_source_and_olean_hashes_verified=True, compiler_log_bytes=logs,
    compiled_theorems_with_complete_axiom_audit=len(expected), permitted_axiom_reports=len(reports),
    axiom_free=len(empty), source_warnings=warnings, complete_success=success)
(dest / 'ROOT_VERIFIED_RECEIPT.json').write_text(json.dumps(result, indent=2)+'\n')
core = d.get('verified_core')
if core and core['succeeded']:
    code = src['VerifiedCoreGuard']
    step = core['step']
    rawlog = z.read(step['log'])
    assert step['exit_code'] == 0 and sha(code.encode()) == step['source_sha256']
    assert sha(z.read('lib/lean/VerifiedCoreGuard.olean')) == step['olean_sha256']
    assert sha(rawlog) == step['log_sha256']
    outputs = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", rawlog.decode()))
    free_outputs = re.findall(r"'([^']+)' does not depend on any axioms", rawlog.decode())
    expected = set(re.findall(r'^#print axioms (\S+)$', code, re.M))
    imports = set(re.findall(r'^import (\w+)$', code, re.M))
    assert len(expected) == 100 and expected == set(outputs) | set(free_outputs)
    assert set(core['modules']) == imports
    assert all(set(map(str.strip, a.split(','))) <= {'propext','Classical.choice','Quot.sound'} for a in outputs.values())
    steps = [s for s in d['steps'] if Path(s['source']).stem in imports]
    assert len(steps) == len(imports) and all(s['exit_code'] == 0 for s in steps)
    assert all(logs.get(m) == 0 for m in imports)
    core_result = dict(result)
    core_result.update(scope='100 finite Sidon, endpoint-strip, field-ruler, and harmonic declarations',
        complete_success=True, checked_theorems=100, compiled_theorems_with_complete_axiom_audit=100,
        zero_exit_commands=len(steps)+1, permitted_axiom_reports=len(outputs), axiom_free=len(free_outputs),
        source_warnings={}, compiler_log_bytes={**{m:logs[m] for m in sorted(imports)},'VerifiedCoreGuard':len(rawlog)},
        modules=sorted(imports), exact_guard_command=step['command'], guard_sha256=step['source_sha256'],
        guard_output_sha256=step['log_sha256'], overall_workflow_success=success)
    (dest / 'VerifiedCoreGuard.log').write_bytes(rawlog)
    (dest / 'CORE_VERIFIED_RECEIPT.json').write_text(json.dumps(core_result, indent=2)+'\n')
print(json.dumps(result))
