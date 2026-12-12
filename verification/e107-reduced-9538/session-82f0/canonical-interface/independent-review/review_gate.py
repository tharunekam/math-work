"""Independent, read-only E107 scoped-gate comparison for sess-20261211-2255-82f0.

Only this script's review records are written. No verifier, source generator,
Git mutation, workflow, or Lean process is executed.
"""
from pathlib import Path
import ast
import copy
import hashlib
import json
import subprocess
from datetime import datetime, timezone

REPO = Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
ROOT = REPO / 'verification/e107-reduced-9538/session-82f0/canonical-interface'
GATE = ROOT / 'gate'
OUT = ROOT / 'independent-review'
SESSION = 'sess-20261211-2255-82f0'
CLAIM = 'f5c687fe1a81643dd9bc89615f54710ca72df406'
OLD_SESSION = 'sess-20261211-2304-n2xr'
BASELINE = Path('/workspace/scratch/91ecf0fdc17d/e107-preflight-82f0/raw')
EXPECTED = {
    'check.py': '3351f5ba51b6b7b2e8c971f8f57578eafc78c96c2b10a51362ea026a34911747',
    'request.json': '473671400b87820154750531678bc2e333a513cd5df1ebf9167b561ddec4f9e7',
    'e107-canonical-82f0.yml': '9d25854dd756b4c6aeb7b5c29bbe9aadd9784af45fab3bd257967a28eb992295',
    'staging-manifest.json': '0be9fbf0d1579ca51eaf52b25fb6373606ef0c892e982bedb3f391ba349636a6',
}
ORIGINAL = {
    'check.py': '883173983df1491ab361b856927306990c03417d5b51260fb5d2ecf41ac010ee',
    'request.json': '581eb089ed553346914a306dd22a4d884a5d3114919d94ab23bb5fcc1084311f',
    'e107-canonical-n2xr.yml': '35490fd5fdeabda4ee9acf9311a039015c7be3a2811b69b395b6f5ea137d0ac0',
}

def fp(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def record(p):
    return {'path': str(p.relative_to(REPO)), **fp(p.read_bytes())}

def diff(a, b, path=''):
    if isinstance(a, dict) and isinstance(b, dict):
        result = []
        for k in sorted(a.keys() | b.keys()):
            q = path + '/' + k
            if k not in a:
                result.append({'path': q, 'added': b[k]})
            elif k not in b:
                result.append({'path': q, 'removed': a[k]})
            else:
                result.extend(diff(a[k], b[k], q))
        return result
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return [x for i, (u, v) in enumerate(zip(a, b)) for x in diff(u, v, path + '/' + str(i))]
    return [] if a == b else [{'path': path, 'old': a, 'new': b}]

for name, sha in EXPECTED.items():
    assert fp((GATE/name).read_bytes())['sha256'] == sha, name
for name, sha in ORIGINAL.items():
    b = (GATE/'baseline'/name).read_bytes()
    assert fp(b)['sha256'] == sha and b == (BASELINE/name).read_bytes(), name

manifest = json.loads((GATE/'staging-manifest.json').read_bytes())
assert manifest['session'] == SESSION and manifest['claim_commit'] == CLAIM
assert len(manifest['files']) == 10
for row in manifest['files']:
    assert fp((REPO/row['path']).read_bytes()) == {k: row[k] for k in ('bytes','sha256','git_blob')}, row['path']

old_driver = (GATE/'baseline/check.py').read_bytes()
new_driver = (GATE/'check.py').read_bytes()
old_assertion = f'need(request["session"] == "{OLD_SESSION}", "Wrong owning session")'.encode()
new_assertion = f'need(request["session"] == "{SESSION}", "Wrong owning session")'.encode()
assert old_driver.count(old_assertion) == new_driver.count(new_assertion) == 1
assert new_driver.replace(new_assertion, old_assertion) == old_driver
ast.parse(new_driver)

old_workflow = (GATE/'baseline/e107-canonical-n2xr.yml').read_bytes()
new_workflow = (GATE/'e107-canonical-82f0.yml').read_bytes()
substitutions = [
    ('E107 genuine canonical interface and real child n2xr', 'E107 genuine canonical interface and real child 82f0', 1),
    ('session-n2xr', 'session-82f0', 5),
    ('E107CanonicalN2xr', 'E107Session82f0/Prototype', 4),
    ('e107-canonical-n2xr', 'e107-canonical-82f0', 9),
]
forward = old_workflow
for a, b, count in substitutions:
    assert forward.count(a.encode()) == count
    forward = forward.replace(a.encode(), b.encode())
assert forward == new_workflow
inverse = new_workflow
for a, b, count in reversed(substitutions):
    assert inverse.count(b.encode()) == count
    inverse = inverse.replace(b.encode(), a.encode())
assert inverse == old_workflow

old = json.loads((GATE/'baseline/request.json').read_bytes())
new = json.loads((GATE/'request.json').read_bytes())
expected = copy.deepcopy(old)
expected['session'] = SESSION
expected['claim_commit'] = CLAIM
expected['workflow_path'] = '.github/workflows/e107-canonical-82f0.yml'
source_rows = []
for row, name, offset in zip(expected['stages'], ('Root', 'Child', 'Leaf'), (78, 84, 90)):
    original_row = old['stages'][len(source_rows)]
    source = REPO / f'lemmas/E107Session82f0/Prototype/{name}.lean'
    b = source.read_bytes()
    assert b[offset:offset+1] == b'!'
    assert fp(b[:offset] + b[offset+1:]) == {k: original_row[k] for k in ('bytes','sha256','git_blob')}
    row['source_path'] = str(source.relative_to(REPO))
    row.update(fp(b))
    source_rows.append(record(source))
added = new['provenance']['module_documentation_repair']
assert added['session'] == SESSION and added['claim_commit'] == CLAIM
assert added['original_v2_worker'] == '3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1'
assert added['original_v2_run'] == 48930296156 and added['original_artifact_id'] == 16598232335
assert added['original_artifact_sha256'] == '8bb98bb26c1172ad67b59850e8cb1e24e29f6162aaf1e1713f6074382406b545'
assert added['full_990_scope_claimed'] is False and added['publication_scope_claimed'] is False
assert {added['original_driver_sha256'], added['original_request_sha256'], added['original_workflow_sha256']} == set(ORIGINAL.values())
expected['provenance']['module_documentation_repair'] = added
assert new == expected, 'Unexpected request delta'
delta = diff(old, new)
allowed_paths = {'/session', '/claim_commit', '/workflow_path', '/provenance/module_documentation_repair'}
allowed_paths |= {f'/stages/{i}/{key}' for i in range(3) for key in ('source_path','bytes','git_blob','sha256')}
assert {row['path'] for row in delta} == allowed_paths
adaptation = json.loads((GATE/'scope-adaptation.json').read_bytes())
assert {row['path']: row for row in delta} == {row['path']: row for row in adaptation['request']['changed_json_paths']}
assert all(old[k] == new[k] for k in ('schema','enabled','scope','upstream','runtime','canonical','execution','audit'))
assert len(new['canonical']) == 6 and len(new['upstream']['trusted_files']) == 98
assert len(new['audit']['examples']) == 3 and len(new['audit']['axiom_names']) == 7
assert len(set(new['audit']['axiom_names'])) == 7

# Parse YAML and check shell syntax without executing any workflow code.
import yaml
workflow = yaml.load(new_workflow, Loader=yaml.BaseLoader)
assert workflow['permissions'] == {'contents': 'read'}
assert len(workflow['jobs']) == 1
job = workflow['jobs']['canonical']
assert job['runs-on'] == 'ubuntu-24.04' and job['timeout-minutes'] == '335'
shell_blocks = [s['run'] for s in job['steps'] if 'run' in s]
for text in shell_blocks:
    out = subprocess.run(['bash','-n'], input=text.encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    assert out.returncode == 0 and not out.stderr, out.stderr.decode()
assert not (REPO/'.github/workflows/e107-canonical-82f0.yml').exists(), 'Review expected inactive draft'

report = {
    'schema': 'e107-independent-scope-gate-review-v1', 'session': SESSION,
    'observed_utc': datetime.now(timezone.utc).isoformat(), 'status': 'PASS_SOURCE_REVIEW_ONLY',
    'claim_commit': CLAIM, 'reviewer': '/root/audit_upstream_prs',
    'source_checkpoint': '2720cdf5de5da3114b8afa16fbe5079000549311',
    'gate_manifest': record(GATE/'staging-manifest.json'),
    'controls': [record(GATE/n) for n in EXPECTED if n != 'staging-manifest.json'],
    'driver_change': 'Exactly one owning-session literal; reversing it reproduces the original 29385 bytes and original AST.',
    'workflow_substitutions': [{'old':a,'new':b,'occurrences':c} for a,b,c in substitutions],
    'workflow_inverse_exact': True, 'bash_syntax_blocks_checked': len(shell_blocks),
    'request_changed_paths': delta,
    'sources': source_rows,
    'gates_preserved': {'stock_acceptances':3, 'strict_native_compiler_fresh_kernel_pairs':4,
                       'ordered_named_axiom_audits':7, 'exact_type_examples':3,
                       'genuine_canonical_ancestors':6, 'trusted_upstream_files':98,
                       'runtime_and_full_tools_pins_identical':True, 'execution_policy_identical':True,
                       'all_original_provenance_retained':True},
    'qualification': 'Historical e1153699066dbbc514af8075a7af96bf1d6ac733 pin remains explicit. Separately archived current-main comparison establishes equivalent mathematical/checker inputs; complete tools tree changed in two unused orchestration files.',
    'new_lean_execution':False, 'new_acceptance':False, 'workflow_activated':False,
    'all_990_canonical_leaves_proved':False, 'root_problem_proved':False, 'publication_performed':False,
}
report_path = OUT/'gate-review.json'
report_path.write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
staging = {'session':SESSION,'status':'INDEPENDENT_GATE_REVIEW_ONLY',
           'files':[record(Path(__file__).resolve()),record(report_path)]}
(OUT/'gate-review-staging.json').write_text(json.dumps(staging,indent=2,sort_keys=True)+'\n')
print(json.dumps({'review':record(report_path),'manifest':record(OUT/'gate-review-staging.json'),
                  'request_deltas':len(delta),'source_review_only':True},sort_keys=True))
