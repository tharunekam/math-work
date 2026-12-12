#!/usr/bin/env python3
"""Static independent review of the frozen Outer61 actual-fork verifier support."""
from pathlib import Path
import ast, datetime, difflib, hashlib, importlib.util, json, sys
sys.dont_write_bytecode=True
OUT=Path(__file__).resolve().parent
WORK=OUT.parents[2]
SUB=WORK/'math-work/verification/erdos1052/session-n2xr/outer61-subset'
PACK=SUB/'replay-stock-audit'
OLD=SUB/'initial-stock-audit'
CONCRETE=OUT.parent/'outer61-concrete-replay-review'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def obj(p):return json.loads(p.read_bytes())
def need(ok,why):
    if not ok:raise ValueError(why)
def api(x):return json.loads(x['result']['structuredContent']['content'])

raw_index=(PACK/'AUDIT_SHA256SUMS.json').read_bytes()
need(sha(raw_index)=='1fb5f34a0810b0c21d0c77f640f52d4529dbc6e30c38282e50b370eed7f95c93','Frozen support index')
index=json.loads(raw_index)
need(len(index)==len({r['path'] for r in index})==16,'Support index cardinality')
for row in index:
    b=(PACK/row['path']).read_bytes()
    need(len(b)==row['bytes'] and sha(b)==row['sha256'] and blob(b)==row['git_blob'],'Full support bytes: '+row['path'])
old_pins=obj(OLD/'pins.json');pins=obj(PACK/'pins.json');manifest=obj(PACK/'expected-manifest.json')
need(sha((PACK/'pins.json').read_bytes())=='f8f8ae726d454760560e4de142d74fd2b2a92b8dfd0d5c1a59d41d06b6056e8d','Actual support pins')
need((PACK/'expected-manifest.json').read_bytes()==(CONCRETE/'replay-manifest.json').read_bytes(),'Concrete reviewed manifest')
need(pins['verification_mode']=='submission_replay' and pins['submission_repository']=='tharunekam/open-math-agents','Required replay mode/repository')
need(pins['submission_commit']==manifest['submission_commit']=='5dd8a0aba524b192d578bdd835a4765744977a53','Actual commit')
need(pins['expected_clean_tree']==manifest['expected_clean_tree']=='05ca1320b99e68e147e58d29acb07ae4dd801ed0','Actual tree')
need(pins['upstream_base']==manifest['upstream_base']=='3a940323db2da627117089ffd0895be86517d379','Fresh sole parent')
for key in ['source','trusted_inputs','theorem','target','expected_target','source_checkpoint','formal_commit','mathlib_commit','lean_commit','expected_import_path','expected_import_git_blob','frozen_source_lines','frozen_source_imports','receipt_markers']:
    need(pins[key]==old_pins[key],'Unexpected source/guard/checker/toolchain pin change: '+key)
need(pins['source']['sha256']=='e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978' and pins['source']['bytes']==457496,'Accepted source pin')
worker=obj(OUT.parent/'outer61-actualfork-review/immutable-worker-readbacks.json')
need((worker['worker'],worker['run_id'],worker['job_id'],worker['run_attempt'])==('cef3d622e457234987c04b8fdce783efdab7878f',48924923529,150472963785,1),'Real worker/run/job')
for row in worker['files']:
    pin=pins[row['key']];b=row['content'].encode()
    need(row['path']==pin['path'] and len(b)==pin['bytes'] and sha(b)==pin['sha256'] and blob(b)==row['sha']==pin['git_blob'],'Own immutable worker file: '+row['key'])
    need(row['display_url']=='https://github.com/tharunekam/math-work/blob/'+worker['worker']+'/'+pin['path'],'Own immutable worker routing: '+row['key'])
source=next(x['content'].encode() for x in worker['files'] if x['key']=='source')
initial=SUB/'stock-run-48920464075'
need(source==(initial/'archive/submission.lean').read_bytes(),'Initial accepted complete source equality')
initial_receipt_raw=(initial/'archive/receipt.json').read_bytes();initial_receipt=json.loads(initial_receipt_raw)
need(sha(initial_receipt_raw)==pins['initial_stock_acceptance']['receipt_sha256']=='895d63537fcf9c13f97f4286c6e53f27a200b0976596232b150372b3fe04463d','Raw initial receipt binding')
need(initial_receipt['exit_code']==0 and initial_receipt['verdict']['ok'] is True and initial_receipt['verdict']['verdict']=='accepted','Initial official acceptance')
need(sha((initial/'artifact.zip').read_bytes())==pins['initial_stock_acceptance']['artifact_sha256'],'Initial original ZIP binding')
need(pins['initial_stock_acceptance']==manifest['initial_stock_acceptance'],'Initial provenance metadata')

own_can=obj(CONCRETE/'canonical-readbacks.json')['readbacks'];can=obj(PACK/'canonical-base-readbacks.json')
for theirs,ours in [('commit','base'),('root_tree','root'),('tools_tree','tools'),('data_tree','data')]:
    a,b=can[theirs],api(own_can[ours])
    need(a['sha']==b['sha'],'Independent canonical object identity: '+theirs)
    if 'tree' in a and isinstance(a['tree'],list):
        need([(x['path'],x['mode'],x['type'],x['sha']) for x in a['tree']]==[(x['path'],x['mode'],x['type'],x['sha']) for x in b['tree']],'Complete canonical entries: '+theirs)
need(can['parent_import']['content']==own_can['prerequisite']['result']['structuredContent']['content'],'Full canonical prerequisite')
need(pins['canonical_objects']=={'tools':can['tools_tree']['sha'],'data/catalog.json':pins['trusted_inputs']['data/catalog.json']['git_blob']},'Actual binding canonical objects')
fork=obj(PACK/'fork-immutable-readbacks.json');own_fork=obj(CONCRETE/'fork-readbacks.json')
need(fork['repository']==pins['submission_repository'],'Direct fork repository')
need(fork['commit']['sha']==api(own_fork['commit'])['sha']==pins['submission_commit'],'Independent direct fork commit')
need(fork['commit']['tree']['sha']==fork['root_tree']['sha']==pins['expected_clean_tree'],'Direct fork tree')
need([x['sha'] for x in fork['commit']['parents']]==[pins['upstream_base']],'Direct fork sole parent')
need(fork['source']['content'].encode()==source==own_fork['source']['result']['structuredContent']['content'].encode(),'Full direct fork source independently matches')
need(fork['compare']['total_commits']==1 and len(fork['compare']['files'])==1,'Direct fork one-file comparison')
need(fork['compare']['files']==api(own_fork['compare'])['files'],'Independent exact changed-file list')

pairs=[('outer61_common.py','outer61_common.py','common-adaptation.patch'),('authenticate_initial_artifact.py','authenticate_actual_artifact.py','authenticator-adaptation.patch'),('review_initial.py','review_actual.py','review-adaptation.patch')]
patches={}
for old,new,patch in pairs:
    before=(OLD/old).read_text();after=(PACK/new).read_text()
    actual=''.join(difflib.unified_diff(before.splitlines(keepends=True),after.splitlines(keepends=True),fromfile='accepted-initial/'+old,tofile='actual-replay/'+new))
    need(actual==(PACK/patch).read_text(),'Undocumented verifier change: '+new)
    ast.parse(after);patches[patch]={'bytes':len(actual.encode()),'sha256':sha(actual.encode())}
old_common=ast.parse((OLD/'outer61_common.py').read_text());new_common=ast.parse((PACK/'outer61_common.py').read_text())
old_functions={n.name:ast.dump(n,include_attributes=False) for n in old_common.body if isinstance(n,ast.FunctionDef)}
new_functions={n.name:ast.dump(n,include_attributes=False) for n in new_common.body if isinstance(n,ast.FunctionDef)}
need(old_functions==new_functions,'Common helper/scanner function changed')
before_review=ast.parse((OLD/'review_initial.py').read_text());after_review=ast.parse((PACK/'review_actual.py').read_text())
def accepted_block(tree):
    return next(n for n in ast.walk(tree) if isinstance(n,ast.If) and isinstance(n.test,ast.Name) and n.test.id=='accepted')
need(ast.dump(accepted_block(before_review),include_attributes=False)==ast.dump(accepted_block(after_review),include_attributes=False),'Official acceptance/diagnostic gates changed')
need((PACK/'parse_stock_diagnostics.py').read_bytes()==(OLD/'parse_stock_diagnostics.py').read_bytes(),'Reviewed parser changed')
for path,key in [('canonical-check.sh','tools/check.sh'),('canonical-oma_guard.lean','tools/oma_guard.lean')]:
    b=(PACK/path).read_bytes();need(sha(b)==pins['trusted_inputs'][key]['sha256'] and blob(b)==pins['trusted_inputs'][key]['git_blob'],'Frozen canonical source: '+path)
# The already accepted real nonce provides a concrete, non-placeholder reconstruction.
prior=obj(OUT.parent/'outer61-initial-artifact-review/independent-review.json')
spec=importlib.util.spec_from_file_location('outer61_replay_common_review',PACK/'outer61_common.py')
common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common);common.load_pins()
layout=common.reconstruct_layout(source,(PACK/'canonical-oma_guard.lean').read_bytes(),'#oma_guard proof OMA.solution '+pins['expected_target'],prior['trace_metadata']['nonce'],'OMA.solution')
manual=prior['independent_dynamic_source_layout']
need(layout['expected_generated_lines']=={k:manual[k] for k in ['guard','nonce','axioms']} and layout['generated_sha256']==manual['generated_sha256'] and layout['generated_bytes']==manual['generated_bytes'],'Unchanged dynamic four-import reconstruction')
need(layout['guard_insertion_after_line']==4 and layout['guard_inserted_lines']==127 and layout['source_line_mapping_threshold']==131,'Dynamic source mapping')
(OUT/'immutable-worker-readbacks.json').write_bytes((OUT.parent/'outer61-actualfork-review/immutable-worker-readbacks.json').read_bytes())
report={
 'session_id':'sess-20261211-2304-n2xr','reviewer':'submission_review','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'review_status':'PASS_STATIC_ACTUAL_FORK_ARTIFACT_SUPPORT_REVIEW_VERDICT_PENDING','actual_run_id':worker['run_id'],'actual_job_id':worker['job_id'],'worker_commit':worker['worker'],'run_attempt':1,
 'support_index_sha256':sha(raw_index),'all_indexed_support_files_verified':len(index),'support_bytes':sum(r['bytes'] for r in index),
 'source_sha256':pins['source']['sha256'],'source_git_blob':pins['source']['git_blob'],'source_bytes':pins['source']['bytes'],'actual_fork_commit':pins['submission_commit'],'actual_fork_tree':pins['expected_clean_tree'],'sole_base':pins['upstream_base'],
 'canonical_objects':pins['canonical_objects'],'immutable_worker_file_pins':{k:pins[k] for k in ['workflow','driver','manifest','source']},
 'pins_sha256':sha((PACK/'pins.json').read_bytes()),'verifier_script_hashes':{k:sha((PACK/k).read_bytes()) for k in ['outer61_common.py','authenticate_actual_artifact.py','review_actual.py','parse_stock_diagnostics.py']},
 'all_documented_adaptation_patches_byte_exact':patches,'all_common_helper_function_asts_unchanged':True,'official_acceptance_conditional_ast_unchanged':True,
 'own_direct_worker_fork_and_canonical_readbacks_agree':True,'initial_accepted_source_and_raw_receipt_and_zip_verified':True,'dynamic_layout_reproduces_prior_real_initial_trace':layout,
 'new_required_gates':['submission_replay required; no initial-mode acceptance fallback','Exact repository, real commit/tree, sole canonical parent and one added proof','Exact before/after submission binding equality including tools tree and catalog','Complete source equality with initial accepted bytes and direct immutable fork source','Raw initial accepted receipt digest and official accepted exit0','Full direct fork root comparison and exact canonical prerequisite bytes'],
 'retained_gates':['GitHub artifact digest/size/run/worker','Bounded safe ZIP/index verification with no differing-file overwrite','Immutable source/manifest/command/stream/stock/compiler/trusted-input binding','Only canonical imported-module build fault permits a fixed-command retry','Raw job-log receipt equality and real completed run/job','Position-bound guard, runtime nonce, allowed axiom report and official accepted exit0','Full original warning and error diagnostics retained'],
 'actual_artifact_review_completed':False,'official_verdict':'PENDING','remote_mutations':False,'lean_launches':0,'artifact_downloads':0,
 'limits':['The real completed ZIP, metadata, raw log, exact commands and runtime nonce must still pass terminal authentication; this static review is not acceptance.',
           'The transport retains the reviewed portable verdict-path suffix check; the second terminal review will also verify the full actual command and cwd.',
           'Exact100644 Git mode is enforced by the immutable runner workflow and driver; the terminal review must authenticate successful execution of those gates.',
           'The reproduced layout uses the prior accepted initial nonce only to verify unchanged mapping; it is not the nonce for the pending actual replay.',
           'No source, workflow, shared state or verifier policy was modified by this review.']}
(OUT/'independent-support-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['review_status','actual_run_id','actual_job_id','support_index_sha256','all_indexed_support_files_verified','all_common_helper_function_asts_unchanged','official_acceptance_conditional_ast_unchanged']},indent=2))
