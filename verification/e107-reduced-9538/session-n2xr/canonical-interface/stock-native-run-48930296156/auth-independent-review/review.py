#!/usr/bin/env python3
import ast, hashlib, json
from pathlib import Path
from datetime import datetime, timezone
HERE=Path(__file__).resolve().parent
WORK=HERE.parents[2]/'math-work'
BASE=WORK/'verification/e107-reduced-9538/session-n2xr/canonical-interface'
PEER=BASE/'stock-native-run-48930296156/auth'
def fp(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
before={f.name:fp(f.read_bytes()) for f in PEER.iterdir() if f.is_file()}
index=json.loads((PEER/'AUTHENTICATOR_INDEX.json').read_text())
assert len(before)==11 and len(index['files'])==10
for row in index['files']:assert fp((WORK/row['path']).read_bytes())=={k:row[k] for k in ('bytes','sha256','git_blob')}
template=(PEER/'reviewed-template.py').read_bytes()
bound=(PEER/'audit_artifact.py').read_bytes()
assert template==(BASE/'native-prefix-fix-v2/audit_artifact.template.py').read_bytes()
assert fp(template)['sha256']=='5b1490f8bc9c7c5dd788a7e90127024668af8f69ef87e185a29ce62c53c0947d'
assert fp(bound)['sha256']=='f60a7c3d3468d27c70bed1de159e942762b8512f9320a5397c62ce3ba9abc6fe'
substitutions=[(b'RUN = 0',b'RUN = 48930296156'),(b'JOB = 0',b'JOB = 150490636915'),(b'HEAD = "' + b'0'*40+b'"',b'HEAD = "3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1"')]
expected=template
for old,new in substitutions:
 assert expected.count(old)==1 and bound.count(new)==1
 expected=expected.replace(old,new,1)
assert bound==expected
reversed_bound=bound
for old,new in reversed(substitutions):reversed_bound=reversed_bound.replace(new,old,1)
assert reversed_bound==template and ast.dump(ast.parse(reversed_bound),include_attributes=False)==ast.dump(ast.parse(template),include_attributes=False)
calls=lambda b:[ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(b)) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='need']
assert calls(template)==calls(bound) and len(calls(bound))==100
functions=lambda b:{n.name:ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(b)) if isinstance(n,ast.FunctionDef)}
assert functions(template)==functions(bound)
for name,sha in [('source-check.py','883173983df1491ab361b856927306990c03417d5b51260fb5d2ecf41ac010ee'),('source-request.json','581eb089ed553346914a306dd22a4d884a5d3114919d94ab23bb5fcc1084311f'),('source-workflow.yml','35490fd5fdeabda4ee9acf9311a039015c7be3a2811b69b395b6f5ea137d0ac0'),('formal-lakefile.toml','738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c')]:assert before[name]['sha256']==sha
assert {f.name:fp(f.read_bytes()) for f in PEER.iterdir() if f.is_file()}==before
report=dict(schema='e107-independent-v2-authenticator-binding-review-v1',session_id='sess-20261211-2304-n2xr',reviewer='/root/submission_review',reviewed_utc=datetime.now(timezone.utc).isoformat(),status='PASS_CONSTANT_ONLY_ACTUAL_BINDING',run=48930296156,job=150490636915,worker='3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1',workflow_id=450683867,files=before,template=fp(template),bound=fp(bound),substitution_count=3,reverse_byte_exact=True,entire_normalized_AST_identical=True,all_functions_unchanged=True,need_calls=100,peer_inputs_unchanged=True,terminal_acceptance_claimed=False,full_990_proved=False,limits=['No run polling, artifact download or Lean execution occurred.','This binds the previously reviewed auditor to the actual worker/run/job only; it does not replace completed run metadata and original artifact authentication.','The official Formal Conjectures lakefile is unchanged from the earlier immutable read; no fresh file fetch is claimed by this reviewer.'])
(HERE/'independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'report':fp((HERE/'independent-review.json').read_bytes()),'bound':fp(bound)},indent=2))
