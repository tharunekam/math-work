from pathlib import Path
import datetime as dt
import hashlib
import json
import subprocess

ROOT=Path('/workspace/scratch/448e01ac7b0a')
REPO=ROOT/'e128-coordination-026b'
LOCAL=ROOT/'e128-026b'
PREFIX='verification/erdos128/session-026b/d2-closeout/'
OLD='verification/erdos128/session-941d/d2-closeout/claim.json'
SESSION='sess-20261214-0607-026b'
def g(*a): return subprocess.check_output(['git','-C',str(REPO),*a])
def dump(x): return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
base=g('rev-parse','HEAD').decode().strip()
assert base=='36ca09f5d8f4bedf3b734bea01cc4058dfff4dda'
assert not g('status','--porcelain')
assert g('rev-parse','FETCH_HEAD').decode().strip()==base
tree=g('rev-parse',base+'^{tree}').decode().strip()
oldraw=g('show',base+':'+OLD);old=json.loads(oldraw)
assert old['session_id']=='sess-20261214-0559-941d'
assert old['status']=='CLAIMED_ORIGINAL_ARTIFACT_CLOSEOUT'
last=g('log','-1','--format=%H%n%cI%n%s','--grep=sess-20261214-0559-941d',base).decode().splitlines()
assert last[0]=='626922b236d57f880c97b8fd64264cd9b5b9e0d0'
now=dt.datetime.now(dt.timezone.utc);age=(now-dt.datetime.fromisoformat(last[1])).total_seconds()
assert age>1800
workflow='.github/workflows/erdos128-d2-receipt-closeout-session-026b.yml'
absent=[PREFIX,workflow,old['hosted_receipt_only_extension']['workflow_path'],old['hosted_receipt_only_extension']['activation_path']]
for path in absent: assert not g('ls-tree','-r','--name-only',base,path),path
ledger=g('show',base+':SWARM_STATE.md').decode()
assert ledger==(LOCAL/'eligibility/SWARM_STATE.md').read_text()
report_path=LOCAL/'eligibility/eligibility.json'
assert hashlib.sha256(report_path.read_bytes()).hexdigest()=='8129bf160c190c8b5099f8bd8dd96c7dfe1ddf5a3f2d266be3691b8f7f30f174'
basis='User-authorized30-minute no-push rule. Fresh complete ledger/native history preserves latest941d commit11:19:31UTC; planned receipt-only workflow and activation are absent. Adopt only original receipt/source/import/type authentication and release.'
claim={'schema':'e128-d2-successor-receipt-claim-v1','session_id':SESSION,'scope':'d2_full_receipt_closeout_026b','status':'CLAIMED_RECEIPT_ENGINEERING','claimed_utc':now.isoformat(),'problem':'Erdos128.erdos_128','branch':'swarm/problem-Erdos128.erdos_128','observed_head':base,'observed_tree':tree,'observed_ledger_git_blob':g('rev-parse',base+':SWARM_STATE.md').decode().strip(),'prior_scope':old['scope'],'prior_owner':old['session_id'],'prior_owner_latest_commit':last[0],'prior_owner_latest_commit_utc':last[1],'prior_owner_silence_seconds':age,'takeover_basis':basis,'adopted_original_scopes':old['transferred_scopes'],'owned_paths':[PREFIX,workflow],'old_claim_metadata_path':OLD,'original_source':old['source'],'original_run':old['original_run'],'original_receipts':old['original_receipts'],'expected_counts':old['expected_counts'],'source_and_original_parser_changes':False,'new_lean_or_kernel_job':False,'current_acceptance':False,'required_work':['Bind original plan/materialization/source/runtime/parser closure and five original exact final contracts.','Reconcile24actual shard receipts, including13preserved prior audits, using the unchanged frozen parser semantics.','Prepare and independently review a data-only final receipt adapter; authenticate1472raw final proof commands,44strict/native pairs,1314named reports,1286same-run imports and original endpoints.','Use read-only hosted receipt authentication for original25durableZIPs. Execute no archive code, no Lean/kernel, no final_receipt.py rebuild, and no Git mutation. Preserve every failed prefix.','Record complete source-bound acceptance and limits, obtain independent actual review, then release only this successor and adopted D2 scopes.'],'permissions':{'contents':'read','actions':'read'},'object_body_reauthentication':'Do not infer a new local body rehash from receipt metadata; explicitly distinguish the original same-run importer evidence.','preserved_scopes':['d0_full_original_donor_46fb','fin10_geometry_closure_3kmy','fin10_sparse_half_endpoint_3kmy','fin10_59_support_lift_3kmy'],'attribution':'Original mathematics/source/native proof credit remains46fb and inherited authors; preserve941d provenance/capacity work.026b contributes receipt authentication and closeout only.','registered_H2_proved':False,'full_Erdos128_proved':False,'stock_verdict':None,'publication':None,'remaining_receipt_obligations':3,'source_sorry_count':0}
transfer=dict(old);transfer.update(status='TRANSFERRED_TO_SUCCESSOR_RECEIPT_ENGINEERING',transferred_utc=now.isoformat(),successor_session_id=SESSION,successor_scope=claim['scope'],successor_claim_path=PREFIX+'claim.json',transfer_basis=basis)
files=[{'path':PREFIX+'claim.json','content':dump(claim)},{'path':OLD,'content':dump(transfer)},{'path':PREFIX+'eligibility/previous-claim-941d.json','content':oldraw.decode()},{'path':PREFIX+'eligibility/prepare_claim.py','content':Path(__file__).read_text()}]
for name in ['eligibility.json','audit_eligibility.py','current-ref.json','current-history.json','operations-relevant.json','actual-run.json','actual-jobs.json','actual-artifacts.json','workflow-941d-1212.json','final-active-941d-1212.json','scope-summary-review.json','exact-941d-ledger-sections.md']:
    path=LOCAL/'eligibility'/name
    files.append({'path':PREFIX+'eligibility/'+name,'content':path.read_text()})
preflight={'schema':'e128-d2-native-successor-preflight-v1','session_id':SESSION,'utc':now.isoformat(),'base':base,'tree':tree,'ledger_blob':claim['observed_ledger_git_blob'],'ledger_sha256':hashlib.sha256(ledger.encode()).hexdigest(),'last_prior_owner_commit':last,'silence_seconds':age,'absent_paths':absent,'native_pull_rebase_passed':True,'native_sparse_worktree_clean':True,'all_original_sources_unchanged':True,'fresh_geometry_claims_preserved':True,'source_work_started':False}
files.append({'path':PREFIX+'eligibility/native-claim-preflight.json','content':dump(preflight)})
for stamp in ['2026-12-14 11:06:11 UTC','2026-12-14 11:19:26 UTC']:
    marker='CLAIMED(sess-20261214-0559-941d, '+stamp+')'
    assert ledger.count(marker)==1
    ledger=ledger.replace(marker,'TRANSFERRED_TO('+SESSION+', '+now.isoformat()+') [historical941d claim at '+stamp+']',1)
addition='\n\n### Original full-D2 receipt closeout stale transfer — '+SESSION+'\n\n'
addition+='CLAIMED('+SESSION+', '+now.isoformat()+'): d2_full_receipt_closeout_026b adopts only941d remaining receipt engineering for original46fb d2_literal_core_two_fifths_46fb and d2_rows_one_four_46fb. Fresh native pull/full-ledger/current-history audit at'+base+' shows941d latest push626922b236d57f880c97b8fd64264cd9b5b9e0d0 at11:19:31UTC, over'+str(int(age//60))+'minutes ago. Planned941d receipt-only workflow/final-active.json remain absent. Apply the user-authorized30-minute no-push rule. Prior claim metadata is explicitly TRANSFERRED and its complete original bytes preserved. Own only session026b/d2-closeout evidence and the separately named session026b receipt-only workflow. Preserve46fb source/proof credit,941d provenance work, separate46fb D0, all current3kmy geometry claims and all peer files.\n\n'
addition+='Original run49250059132/attempt1/activation557df7a1 has26successful jobs. All25raw receiptZIPs are durable at4cc6987098a87798c8092a539febecbe2004302e; current REST identities match. Required whole-run reconciliation is1676strict compile/kernel pairs and11010named reports. Final gate has1472raw proof commands,44new pairs,1314named audits,five original literal contracts and1286same-run imported modules. Sourcef51b76cd/tree f92fd0bb is exactly materialized from basef1df7857 plus archive0e7a438a; lack of a remote ref is expected and must not prompt a source rewrite.\n\n'
addition+='Prepare and independently review a data-only final receipt adapter preserving original bundles.py65c1622a and complete pinned parser closure. Shard-only readers cannot establish final acceptance; do not rerun final_receipt.py. Hosted authentication may read original durable ZIPs and pinned controls with contents/actions read permissions, execute no archive code, run no Lean/kernel and mutate no Git refs. Distinguish original same-run object authentication from any newly rehashed receipt/source bytes. Current acceptance stays pending until exact original final endpoints and all raw gates pass. RegisteredH2/root,stock,publication and leaderboard remain separate. Native pull --rebase preceded this nonforced expected-head claim; immediately fetch/read back, preserve concurrent changes and release unfinished engineering with exact state on handoff.\n'
files.append({'path':'SWARM_STATE.md','content':ledger.rstrip()+addition})
packet={'base':base,'base_tree':tree,'files':files,'claim':claim}
out=LOCAL/'publication/claim-packet.json';out.parent.mkdir(exist_ok=True);assert not out.exists();out.write_text(dump(packet))
print(dump({'base':base,'tree':tree,'files':len(files),'packet_bytes':out.stat().st_size,'silence_minutes':age/60,'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}))
