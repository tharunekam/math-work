"""Bind the unchanged E107 100-check reader to sess-20261211-2255-82f0.

This generator writes only its bound local reader and comparison records. It
does not download an artifact, run the reader, execute Lean, or mutate Git.
"""
from pathlib import Path
from datetime import datetime, timezone
import ast
import difflib
import hashlib
import json

HERE = Path(__file__).resolve().parent
SESSION = 'sess-20261211-2255-82f0'
HEAD = '6e714464e24b10cc610fdd752cf16570c902bac6'
RUN = 48938750033
JOB = 150518332557
WORKFLOW = 450765358
ORIGINAL_SHA = 'f60a7c3d3468d27c70bed1de159e942762b8512f9320a5397c62ce3ba9abc6fe'
SUBSTITUTIONS = [
    ('RUN = 48930296156', 'RUN = 48938750033'),
    ('HEAD = "3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1"', 'HEAD = "6e714464e24b10cc610fdd752cf16570c902bac6"'),
    ('WORKFLOW = 450683867', 'WORKFLOW = 450765358'),
    ('JOB = 150490636915', 'JOB = 150518332557'),
    ('SESSION = "sess-20261211-2304-n2xr"', 'SESSION = "sess-20261211-2255-82f0"'),
    ('"source-check.py": "883173983df1491ab361b856927306990c03417d5b51260fb5d2ecf41ac010ee"', '"source-check.py": "3351f5ba51b6b7b2e8c971f8f57578eafc78c96c2b10a51362ea026a34911747"'),
    ('"source-request.json": "581eb089ed553346914a306dd22a4d884a5d3114919d94ab23bb5fcc1084311f"', '"source-request.json": "473671400b87820154750531678bc2e333a513cd5df1ebf9167b561ddec4f9e7"'),
    ('"source-workflow.yml": "35490fd5fdeabda4ee9acf9311a039015c7be3a2811b69b395b6f5ea137d0ac0"', '"source-workflow.yml": "9d25854dd756b4c6aeb7b5c29bbe9aadd9784af45fab3bd257967a28eb992295"'),
    ('f"e107-canonical-n2xr-{RUN}-{ATTEMPT}"', 'f"e107-canonical-82f0-{RUN}-{ATTEMPT}"'),
    ('"provenance/e107-canonical-n2xr.yml"', '"provenance/e107-canonical-82f0.yml"'),
]

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def row(p):
    return {'path':str(p.relative_to(HERE)),**fp(p.read_bytes())}

run = json.loads((HERE/'metadata/run-initial.json').read_bytes())
jobs = json.loads((HERE/'metadata/jobs-initial.json').read_bytes())
assert run['id'] == RUN and run['head_sha'] == HEAD and run['run_attempt'] == 1
assert run['workflow_id'] == WORKFLOW and run['event'] == 'push'
assert run['repository']['full_name'] == 'tharunekam/math-work'
assert run['path'] == '.github/workflows/e107-canonical-82f0.yml'
assert jobs['total_count'] == len(jobs['jobs']) == 1
assert jobs['jobs'][0]['id'] == JOB and jobs['jobs'][0]['run_id'] == RUN
assert jobs['jobs'][0]['head_sha'] == HEAD and jobs['jobs'][0]['name'] == 'canonical-stock-and-native'
old = (HERE/'audit_artifact.original.py').read_bytes()
assert fp(old)['sha256'] == ORIGINAL_SHA
new = old
for a,b in SUBSTITUTIONS:
    assert new.count(a.encode()) == 1, a
    new = new.replace(a.encode(),b.encode())
inverse = new
for a,b in reversed(SUBSTITUTIONS):
    assert inverse.count(b.encode()) == 1, b
    inverse = inverse.replace(b.encode(),a.encode())
assert inverse == old
old_ast, new_ast = ast.parse(old), ast.parse(new)
def need_calls(tree):
    return [n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id == 'need']
assert len(need_calls(old_ast)) == len(need_calls(new_ast)) == 100
assert ast.dump(ast.parse(inverse)) == ast.dump(old_ast)
assert b'ATTEMPT = 1' in new
expected_pins = {
    'source-check.py':'3351f5ba51b6b7b2e8c971f8f57578eafc78c96c2b10a51362ea026a34911747',
    'source-request.json':'473671400b87820154750531678bc2e333a513cd5df1ebf9167b561ddec4f9e7',
    'source-workflow.yml':'9d25854dd756b4c6aeb7b5c29bbe9aadd9784af45fab3bd257967a28eb992295',
    'formal-lakefile.toml':'738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c',
}
for name,sha in expected_pins.items():
    assert fp((HERE/'sources'/name).read_bytes())['sha256'] == sha
(HERE/'audit_artifact.py').write_bytes(new)
patch = ''.join(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),
                                  fromfile='audit_artifact.original.py',tofile='audit_artifact.py'))
(HERE/'reader-adaptation.diff').write_bytes(patch.encode())
report = {
    'schema':'e107-binding-only-artifact-reader-adaptation-v1', 'session':SESSION,
    'observed_utc':datetime.now(timezone.utc).isoformat(), 'status':'PENDING_INDEPENDENT_REVIEW_NOT_EXECUTED',
    'original':row(HERE/'audit_artifact.original.py'), 'bound':row(HERE/'audit_artifact.py'),
    'run':{'id':RUN,'attempt':1,'head_sha':HEAD,'workflow_id':WORKFLOW,'job_id':JOB},
    'source_checkpoint':'2720cdf5de5da3114b8afa16fbe5079000549311',
    'control_bindings':[row(HERE/'sources'/n) for n in expected_pins],
    'control_provenance':'All three scoped controls were independently read with native git show from the actual activation head; original formal lakefile bytes match unchanged pinned hash.',
    'substitutions':[{'old':a,'new':b,'occurrences':1} for a,b in SUBSTITUTIONS],
    'exact_inverse_recovers_original_bytes_and_ast':True,
    'static_need_call_sites_before':100,'static_need_call_sites_after':100,
    'unchanged':['ATTEMPT=1','repository and branch','all runtime/compiler/checker/lock pins',
                 'strict flags, resource bounds and exact commands','source/type/axiom checks',
                 'stock closure and genuine canonical sidecar provenance',
                 'full ZIP checksum and streaming object SHA256/Git blob hashing',
                 'bounded text-only extraction with native objects retained in original ZIP',
                 'incomplete receipt handling and all completion limits'],
    'additional_acceptance_logic':False,'reader_executed':False,'artifact_downloaded':False,
    'new_lean_execution':False,'new_acceptance':False,
    'root_problem_proved':False,'all_990_canonical_leaves_proved':False,'publication_performed':False,
}
(HERE/'reader-adaptation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
paths = [p for p in HERE.rglob('*') if p.is_file() and p.name != 'staging-manifest.json']
manifest = {'session':SESSION,'status':'PRETERMINAL_READER_SOURCE_ONLY',
            'run_id':RUN,'activation_head':HEAD,'files':[row(p) for p in sorted(paths)]}
(HERE/'staging-manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print(json.dumps({'reader':row(HERE/'audit_artifact.py'),'adaptation':row(HERE/'reader-adaptation.json'),
                  'manifest':row(HERE/'staging-manifest.json'),'file_count':len(paths)},sort_keys=True))
