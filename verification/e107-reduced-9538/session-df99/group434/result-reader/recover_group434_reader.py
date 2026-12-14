#!/usr/bin/env python3
"""Recover exact previously frozen Group434 reader bytes from durable Git inputs. No Lean or artifact acceptance."""
import ast, difflib, hashlib, json, os, subprocess, sys
from datetime import datetime, timezone
from pathlib import Path
repo=Path(sys.argv[1]); out=Path(sys.argv[2])
BASE='e7bf28bb9255e99bf4d62338e1addb9124ac228d'
HEAD='1e84f05dc7c38b3de5ba1bafa76d74f28912b297'
GP='verification/e107-reduced-9538/session-df99/group434/gate/'
BP='verification/e107-reduced-9538/session-df99/group0/result-reader/'
BASE_SHA='53fd09047061b0ca7f142d01b1822c6a8086c474359ab8d5a1331ea3c1343aba'
TARGET_SHA='65e8cae4babf9433e00ae35ef7b33620a073fdae9c2cc54f48848e2d89e5c4d8'
LINT_SHA='484a7c7933be49c6063120964d4f637bd06af7c444d5c006ae2ea9679ebab9aa'
checks=[]; inputs=[]
def need(ok,label):
 checks.append({'check':label,'passed':bool(ok)})
 if not ok: raise ValueError(label)
def fp(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def enc(x): return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def get(ref,path):
 b=subprocess.check_output(['git','-C',str(repo),'show',ref+':'+path],env=dict(os.environ,GIT_NO_LAZY_FETCH='1'))
 inputs.append({'commit':ref,'path':path,**fp(b)})
 return b
need(not out.exists(),'new recovery output')
base=get(BASE,BP+'authenticate.py')
need(fp(base)['sha256']==BASE_SHA and len(base)==52284,'exact reviewed durable baseline')
raw={
 'source-check.py':get(HEAD,GP+'check.py'),
 'formal-lakefile.toml':get(BASE,BP+'frozen-gate/formal-lakefile.toml'),
 'source-workflow.yml':get(HEAD,'.github/workflows/e107-packet-group434-df99.yml'),
 'source-request.json':get(HEAD,GP+'request.json')
}
raw_lint=get(HEAD,GP+'preflight/worktree-v1/audit.json')
raw_review=get(HEAD,GP+'source-review.json')
raw_binding=get(HEAD,GP+'preflight-binding.json')
raw_refresh=get(HEAD,GP+'upstream-refresh.json')
lint=json.loads(raw_lint); review=json.loads(raw_review); binding=json.loads(raw_binding); refresh=json.loads(raw_refresh); request=json.loads(raw['source-request.json'])
need(fp(raw_lint)['sha256']=='07b96feb8135c222f8e6b3090bbba0c8a5d451527df5d466f445a7ae5f2880b2','durable exact raw six-stage lint report')
need(fp(raw_review)['sha256']=='09bcfbd2dc1bc9fa8f60a3e1ded2a7692de329f69d9d5cb594969d01bd79a575','durable exact original source review')
need(binding['lint_report_identity']==fp(raw_lint) and binding['source_review_identity']==fp(raw_review),'immutable lint/source binding')
need(review['status']=='PASS_EXACT_SOURCE_REVIEW' and review['passed_checks']==len(review['checks'])==52 and all(x['passed'] is True for x in review['checks']),'52 original actual source-review passes')
need(lint['status']=='PASS_STATIC_LINT_ONLY' and lint['source_commit'] is None and lint['upstream_commit']=='b91f71606d8d9939e7af985a31ccbe36a5a54818','original lint execution identity')
need([r['id'] for r in lint['stages']]==['root','quadrant','intermediate','leaf16','leaf17','leaf18'],'exact six original lint stages')
need(refresh['previous_commit']==lint['upstream_commit'] and refresh['latest_observed_commit']=='e0cfb9bcffad8152b98f78575076cb4d168872e7' and refresh['complete_tools_tree_identical'] is True and refresh['all_trusted_files_identical'] is True and refresh['all_canonical_ancestors_identical'] is True and refresh['changed_tools_data_paths']==[],'durable unchanged upstream refresh')
provenance={'audit.json':raw_lint,'source-review.json':raw_review,'preflight-binding.json':raw_binding,'upstream-refresh.json':raw_refresh}
for row in lint['stages']:
 need(row['passed'] is True and row['expected_fields_match'] is True and row['exit_code']==0 and row['verdict']['ok'] is True and row['verdict']['errors']==[],'original lint passed '+row['id'])
 for suffix in ['stdout','stderr']:
  name=row[suffix]; b=get(HEAD,GP+'preflight/worktree-v1/'+name)
  need(fp(b)==row[suffix+'_identity'],'original raw lint stream '+name)
  if suffix=='stderr': need(b==b'','empty original lint stderr '+row['id'])
  provenance[name]=b
for row in request['stages']+request['validation_sources']:
 need(fp(get(HEAD,row['source_path']))=={k:row[k] for k in ['bytes','sha256','git_blob']},'immutable actual source '+row['id'])
normalized={
 'schema':'e107-group434-reader-lint-schema-normalization-v1',
 'status':'STATIC_TRANSFORMATION_AND_CURRENT_LINT_PASS_NATIVE_GATE_PENDING',
 'session':'sess-20261214-0410-df99',
 'failed_checks':0,
 'original_lint_status':lint['status'],
 'original_source_review_status':review['status'],
 'normalization_only':True,
 'source_commit':'e33092fcc68cbfa085382c39608d55364a2ec4ce',
 'upstream_commit':'e0cfb9bcffad8152b98f78575076cb4d168872e7',
 'actual_lint_upstream_commit':'b91f71606d8d9939e7af985a31ccbe36a5a54818',
 'actual_lint_source_commit_field':None,
 'executed_linter_report_identity':fp(raw_lint),
 'source_review_identity':fp(raw_review),
 'immutable_binding_identity':fp(raw_binding),
 'upstream_refresh_identity':fp(raw_refresh),
 'linter_runs':[{'stage':row['id'],**row} for row in lint['stages']],
 'source_review_checks_passed':52,
 'preparation_checks_passed_before_normalization':325,
 'normalization':'The original stages rows and their verdict objects are copied unchanged; each row additionally receives stage=id. Metadata status and failed_checks summarize verified actual static-source review and six actual lint passes. No command is rerun or inferred from expected fields. Original receipts and raw streams are retained under lint-provenance/.',
 'new_lint_execution':False,
 'new_lean_execution':False,
 'canonical_acceptance_claimed':False,
 'group434_closed':False
}
raw['source-lint-report.json']=enc(normalized)
need(fp(raw['source-lint-report.json'])['sha256']==LINT_SHA,'exact prior normalized lint SHA256 reproduced')
need([{k:v for k,v in row.items() if k!='stage'} for row in normalized['linter_runs']]==lint['stages'],'lossless stage normalization')
pins={
 'source-check.py':'9f9e8da62fdeff30798126c3e7effafc83c3943b88f0659acdefb6a840515685',
 'formal-lakefile.toml':'738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c',
 'source-workflow.yml':'8493616be4c729512fc7c90a33fbf85f1d27c7e15a26bf7fd73db921b8867d2e',
 'source-request.json':'bac1b589b500a911fbcbfcc838e5c727afb1ccd6ade7f021b9f0d278cd3a3876',
 'source-lint-report.json':LINT_SHA
}
for name,value in pins.items(): need(fp(raw[name])['sha256']==value,'exact frozen input '+name)
old=base.decode(); text=old
replacements=[('Group0','Group434',4),('group0','group434',12),('leaf00','leaf16',4),('leaf01','leaf17',4),('leaf02','leaf18',6),('wrapper00','wrapper16',1),('wrapper01','wrapper17',1),('wrapper02','wrapper18',1),('[4, 2, 3, 0, 0, 0]','[4, 4, 3, 0, 0, 0]',1),('quadrant.H1 for cases0 through162','quadrant.H4 for cases434 through511',1)]
old_pin=next(line for line in old.splitlines() if line.startswith('PINS = '))
replacements.append((old_pin,'PINS = '+repr(pins),1))
for before,after,count in replacements:
 need(text.count(before)==count,'exact substitution count '+before[:65])
 text=text.replace(before,after)
new=text.encode()
need(fp(new)['sha256']==TARGET_SHA and len(new)==52318,'exact prior Group434 reader reproduced')
back=text
for before,after,count in reversed(replacements):
 need(back.count(after)==count,'exact inverse count '+after[:65]); back=back.replace(after,before)
need(back.encode()==base,'full byte-for-byte inverse to reviewed Group0 reader')
need(ast.dump(ast.parse(back),include_attributes=True)==ast.dump(ast.parse(old),include_attributes=True),'full inverse AST and positions')
ast.parse(new)
patch=''.join(difflib.unified_diff(old.splitlines(keepends=True),text.splitlines(keepends=True),fromfile='reviewed-group0/authenticate.py',tofile='group434/authenticate.py')).encode()
# Patch is new recovery evidence; exact reader and normalized-input identities are mandatory.
report={'schema':'e107-group434-exact-reader-recovery-v1','observed_utc':datetime.now(timezone.utc).isoformat(),'session':'sess-20261214-0410-df99','status':'EXACT_PRIOR_READER_AND_NORMALIZED_INPUT_REPRODUCED','baseline':fp(base),'recovered_reader':fp(new),'normalized_lint':fp(raw['source-lint-report.json']),'activation_commit':HEAD,'input_identities':inputs,'checks':checks,'passed_checks':len(checks),'failed_checks':0,'historical_normalization_counter_preserved':325,'historical_preparation_checks_rerun':False,'historical_preparation_report_recreated':False,'actual_artifact_authenticated':False,'new_lint_execution':False,'new_lean_execution':False,'group434_closed':False,'root_problem_proved':False,'publication_performed':False}
out.mkdir(parents=True)
files={'authenticate.py':new,'adaptation.patch':patch,'RECOVERY.json':enc(report),'recover_group434_reader.py':Path(__file__).read_bytes()}
files.update({'frozen-gate/'+name:b for name,b in raw.items()})
files.update({'lint-provenance/'+name:b for name,b in provenance.items()})
files['README.md']=b'''# Exact Group434 reader recovery\n\nThis reconstruction uses durable immutable Git inputs after scratch workspace loss. The recovered reader must match SHA256 65e8cae4babf9433e00ae35ef7b33620a073fdae9c2cc54f48848e2d89e5c4d8 and normalized lint input must match 484a7c7933be49c6063120964d4f637bd06af7c444d5c006ae2ea9679ebab9aa. Eleven explicit substitutions reverse byte for byte to reviewed Group0 reader53fd0904. No acceptance logic is altered.\n\nThe old normalization counter325 is preserved only because it is part of the exact prior normalized input. This recovery has its own fresh check log and does not claim to reproduce the lost original preparation report or timestamps. Original six-stage lint report, source review, binding, upstream refresh, and all twelve raw streams are preserved. No lint, Lean, native gate, or artifact authentication runs here. Actual acceptance requires a separate successful execution of this unchanged recovered reader on the original GitHub artifact plus independently fetched final metadata.\n'''
for name,b in files.items():
 dest=out/name; dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(b)
manifest=[{'path':name,**fp(b)} for name,b in sorted(files.items())]
(out/'RECOVERY_INVENTORY.json').write_bytes(enc(manifest))
(out/'SHA256SUMS').write_text(''.join(fp(f.read_bytes())['sha256']+'  '+f.relative_to(out).as_posix()+'\n' for f in sorted(out.rglob('*')) if f.is_file() and f.name!='SHA256SUMS'))
print(json.dumps({'reader':fp(new),'normalized_lint':fp(raw['source-lint-report.json']),'new_recovery_checks':len(checks),'artifact_acceptance_claimed':False},sort_keys=True))
