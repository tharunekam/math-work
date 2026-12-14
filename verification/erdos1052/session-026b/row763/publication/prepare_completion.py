#!/usr/bin/env python3
"""Prepare exact authenticated row763 receipts and release its own scope only."""
import argparse, hashlib, importlib.util, json, re, subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
REPO=ROOT.parents[1]/'e1052-worktree'
PREFIX='verification/erdos1052/session-026b/row763/'
SESSION='sess-20261214-0607-026b'
SCOPE='h3_ordinary7229_row763_segmented_026b'
CLAIM='305439ed2ffc167d2a14e700c1ca23152123c00b'
FREEZE='f5b801fcc6370ae848a3c4bce058ea1e096542a8'

def binding(raw):return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def git(*args):return subprocess.check_output(['git',*args],cwd=REPO)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--peer-review-sha256',required=True);args=parser.parse_args()
    assert re.fullmatch('[0-9a-f]{64}',args.peer_review_sha256)
    assert not git('status','--porcelain').strip()
    spec=importlib.util.spec_from_file_location('row763_release_guard',ROOT/'harness/publish_owned.py')
    publisher=importlib.util.module_from_spec(spec);spec.loader.exec_module(publisher);publisher.assert_current_claim(REPO)
    head=git('rev-parse','HEAD').decode().strip();tree=git('rev-parse','HEAD^{tree}').decode().strip()
    pins=json.loads((ROOT/'publication/actual-run-pins.json').read_text())
    git('merge-base','--is-ancestor',pins['evidence_commit'],head)
    run=ROOT/'runs/49283135598-1'
    auth_raw=(run/'authentication.json').read_bytes();auth=json.loads(auth_raw)
    transport_raw=(run/'artifact-transport-and-authentication.json').read_bytes();transport=json.loads(transport_raw)
    peer_path=ROOT.parent/'review-763/actual-result-peer-review.json';peer_raw=peer_path.read_bytes();peer=json.loads(peer_raw)
    assert binding(peer_raw)['sha256']==args.peer_review_sha256
    assert peer['blocking_findings']==[] and peer['parent_can_complete_exact_owned_leaf'] is True
    assert peer['status']=='ACTUAL_SOURCE_BOUND_NATIVE_ROW763_REVIEW_PASS'
    assert auth['status']=='AUTHENTICATED_NATIVE_PASS' and auth['native_pass'] is True and auth['root_proved'] is False and auth['stock_checker_verdict'] is None
    assert auth['run_id']==pins['run_id']==49283135598 and auth['job_id']==pins['job_id']==151630824879 and auth['attempt']==1
    for key in ['workflow_commit','source_commit','evidence_commit']:assert auth[key]==pins[key]
    assert transport['status']=='ACTUAL_OUTER_ARTIFACT_AND_NATIVE_TRANSCRIPT_AUTHENTICATED'
    assert transport['reader_execution']['exit_code']==0 and transport['reader_execution']['stderr']['bytes']==0
    assert transport['outer_zip']['bytes']==pins['outer_bytes'] and transport['outer_zip']['sha256']==pins['outer_sha256']
    assert transport['native_archive']['bytes']==pins['archive_bytes'] and transport['native_archive']['sha256']==pins['archive_sha256']
    n=auth['observed_native_plan']['segments'];assert type(n) is int and 36<=n<=64
    gate=auth['canonical'];assert gate['commands']==gate['passed_commands']==2*n+15
    assert gate['native_objects']==gate['headers_checked']==gate['replayed_modules']==n+7
    assert gate['named_axiom_reports']==n+23 and auth['literal_contracts']==3 and auth['literal_sources']==n+7
    assert auth['generation']['cursors']==n+1 and auth['generation']['instructions']==1131
    trace_raw=(run/'observed-cursors.json').read_bytes();trace=json.loads(trace_raw)
    assert binding(trace_raw)==auth['observed_native_plan']['trace'] and trace['segments']==n and trace['cursors'][-1]==[[],0]
    zero_tail=[{'cursor':i,'pending_items':len(c[0])}for i,c in enumerate(trace['cursors'][:-1])if c[1]==0]
    inventory=json.loads((ROOT/'preparation/inventory.json').read_text())
    for row in inventory['files']:
        assert binding((ROOT/row['path']).read_bytes())=={k:row[k]for k in ('bytes','sha256','git_blob')}
        assert git('rev-parse',head+':'+PREFIX+row['path']).decode().strip()==row['git_blob']
    proved_tree=git('ls-tree','-r','-z',pins['source_commit'],'--','lemmas/E1052Session026b/Row763/')
    current_tree=git('ls-tree','-r','-z',head,'--','lemmas/E1052Session026b/Row763/')
    assert proved_tree==current_tree and len([r for r in proved_tree.split(b'\0')if r])==n+2,'Current proof sources differ from authenticated candidate'
    original=json.loads((ROOT/'generation/input-binding.json').read_text())
    utc=datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')
    completion={'schema':'e1052-original-row763-completion-v1','session_id':SESSION,'scope':SCOPE,'status':'PROVED_RELEASED','utc':utc,'completion_base_commit':head,
      'claim_commit':CLAIM,'source_freeze_commit':FREEZE,**{k:pins[k]for k in ['workflow_commit','source_commit','evidence_commit']},
      'original':original['original'],'exact_target':{'manifest_index':763,'mode':'ordinary','base':7229,'table_index':152,'exponent':53,'cutoff':2**49,
      'additional_premises':0,'theorems':['E1052Session026b.Row763.'+x for x in ('position','accepted','closed')],
      'literal_contract_sha256':original['independent_contract']['sha256']},
      'actual_native_gate':{'run_id':pins['run_id'],'job_id':pins['job_id'],'attempt':1,'workflow_id':453521597,'source_modules':n+6,
      'native_objects_and_replays':n+7,'commands':2*n+15,'passed_commands':gate['passed_commands'],'named_axiom_reports':n+23,'literal_contracts':3,
      'segments':n,'full_cursors':n+1,'segment_fuel':32,'encoded_actions':1131,'full_evaluator_action_count':None,'final_cursor':[[],0],
      'nonterminal_zero_code_cursors':zero_tail,'lean_toolchain':'leanprover/lean4:v4.33.1','compiler_commit':'819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
      'runtime_manifest_sha256':'58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a',
      'standard_axioms_only':['propext','Classical.choice','Quot.sound'],'memory_mib':3500,'compile_seconds':300,'kernel_seconds':300,
      'maximum_recorded_rss_bytes':gate['max_peak_rss_bytes'],'slowest_command':gate['slowest_command']},
      'authentication':{'reader_sha256':'e9ccd71be298bd5bbd64694e3eb3927f40d6115488473ffd2469a574bab734c1','reader_executions':1,'require_pass':True,'exit_code':0,
      'report':binding(auth_raw),'peer_review':binding(peer_raw),'peer_checks':peer['checks_passed'],'transport':binding(transport_raw),
      'artifact_id':pins['artifact_id'],'outer_zip_bytes':pins['outer_bytes'],'outer_zip_sha256':pins['outer_sha256'],'outer_members_checked':transport['outer_members'],
      'native_archive':auth['archive'],'native_payload_durable_path':PREFIX+'runs/49283135598-1/row763-complete.tar.gz'},
      'source_sorry_count':0,'admit_count':0,'custom_axioms':0,'unfinished_claims_in_this_scope':[],'original_historical_failure_preserved':True,
      'whole_H3_proved':False,'stock_checker_verdict':None,'upstream_submission':None,'upstream_merged':False,
      'boundary':'Only the unchanged original row763 theorem triple is complete. The original certificate, full pending cursor, search53/cutoff49 and final empty cursor are preserved. H3 assembly and upstream publication are separate.'}
    (ROOT/'completion.json').write_text(json.dumps(completion,indent=2)+'\n')
    markdown=f'''# Row763 completed and ownership released\n\nSession `{SESSION}` completed `{SCOPE}` at {utc}. The unchanged original ordinary7229, table index152, search exponent53 and cutoff2^49 retain all original guards and the full packed certificate. The position, accepted and closed conclusions have no added premises.\n\nActual [run49283135598](https://github.com/tharunekam/math-work/actions/runs/49283135598) passed all{2*n+15} commands, {n+6} compiled source modules, {n+7} separate native kernel replays/objects, {n+23} standard-only named axiom reports and3 independent literal contracts. The real full-cursor trace has{n} fuel32segments/{n+1} endpoints and terminates exactly([],0). Nonterminal code-zero cursors: {zero_tail}. The1131 encoded instructions are not asserted to count all evaluator steps.\n\nFrozen readere9ccd71b ran once with --require-pass, exit0 and empty stderr, authenticating every original native/source/raw receipt and archive member. Independent actual-result review passed{peer['checks_passed']} checks. No second native job or artifact code was executed during authentication. Complete terminal API metadata, exact reader command and raw streams, transport identities, inventories and reports are under runs/49283135598-1/.\n\nCandidate `{pins['source_commit']}`; full native evidence `{pins['evidence_commit']}`. The original {pins['archive_bytes']}-byte tar remains at runs/49283135598-1/row763-complete.tar.gz in that commit, SHA256 `{pins['archive_sha256']}`. The complete original Actions artifact{pins['artifact_id']} was size/hash/CRC checked. Sealed RAM input preserved the frozen reader while avoiding redundant disk copies.\n\nTo reproduce, retrieve those exact archive bytes and invoke the recorded authentication-command.json, replacing only the /proc/self/fd/N input with the ordinary archive file. Preserve the reader, serializer, original metadata/commits and --require-pass. The monolithic kernel-memory failure remains historical evidence.\n\nIntegration: import `lemmas.E1052Session026b.Row763.Final`; use `E1052Session026b.Row763.position`, `.accepted` and `.closed`. The independent contract file repeats the full original literal statements. Preserve Witeg/PureNumericDefault, d425/324f/ced9/f2f3,7a76,df99 and026b attribution. This completion releases only this finite row; wholeH3, stock checking and upstream submission/merge remain separate.\n'''
    (ROOT/'COMPLETION.md').write_text(markdown)
    files={}
    for p in sorted(run.iterdir()):
        if p.is_file() and (p.suffix in ('.json','.log','.stdout','.stderr')):
            assert 'private' not in p.name and 'download-request' not in p.name
            files[PREFIX+'runs/49283135598-1/'+p.name]=p.read_bytes().decode('utf-8')
    for rel in ['completion.json','COMPLETION.md','publication/source-freeze-readback.json','publication/activation-readback.json',
      'publication/disk-duplicate-cleanup.json','publication/actual-run-pins.json','publication/transport-preparation.json',
      'publication/authenticate_in_memory.py','publication/prepare_transport.py','publication/prepare_completion.py']:
        files[PREFIX+rel]=(ROOT/rel).read_text()
    files[PREFIX+'review/actual-result-peer-review.json']=peer_raw.decode()
    live_claim=json.loads(git('show',head+':'+PREFIX+'claim.json'))
    assert live_claim['scope']==SCOPE and live_claim['session_id']==SESSION and live_claim['status']=='CLAIMED'
    live_claim.update(status='PROVED_RELEASED',completed_utc=utc,original_claim_commit=CLAIM,completion_receipt=PREFIX+'completion.json',actual_run_id=49283135598,unfinished_claims_in_this_scope=[])
    files[PREFIX+'claim.json']=json.dumps(live_claim,indent=2)+'\n'
    for p in sorted((ROOT.parent/'review-763').iterdir()):
        if p.is_file() and p.suffix in ('.json','.py','.stdout','.stderr'):
            files[PREFIX+'review/'+p.name]=p.read_text()
    ledger=git('show',head+':SWARM_STATE.md').decode();lines=ledger.splitlines(keepends=True);changed=0
    for i,line in enumerate(lines):
        if SCOPE in line and re.match(r'^CLAIMED\('+re.escape(SESSION)+r',',line):
            lines[i]=re.sub(r'^CLAIMED\([^)]*\)','PROVED_RELEASED('+SESSION+', '+utc+')',line,count=1);changed+=1
    assert changed>=1,'No own current claim records'
    note=f'\n\n## Original row763 proved and released — {SESSION} — {utc}\n\nPROVED_RELEASED({SESSION}, {utc}) — {SCOPE}. The unchanged ordinary7229/index152/search53/cutoff2^49 position/accepted/closed triple is proved without added premises. Actual run49283135598/job151630824879, candidate{pins["source_commit"]}, evidence{pins["evidence_commit"]}. All{2*n+15} strict canonical commands,{n+6} compiled modules,{n+7} separate kernel replays/objects,{n+23} standard-only named audits and3 literal contracts passed. Actual{n} full-cursor segments retain all code-zero pending work and end exactly([],0); nonterminal code-zero boundaries{zero_tail}. Frozen readere9ccd71b with --require-pass exited0, full artifact authenticated, independent actual review passed{peer["checks_passed"]} checks. Receipt SHA{binding(auth_raw)["sha256"]}; durable completion {PREFIX}completion.json. Source sorrys0, admits0, custom axioms0; no unfinished row763 claim. Preserve every peer, original authorship and b3e8 H3 assembly/publication. WholeH3, stock/upstream/merge remain outside this finite scope.\n'
    files['SWARM_STATE.md']=''.join(lines).rstrip()+note
    for path,text in files.items():
        if path in ('SWARM_STATE.md',PREFIX+'claim.json'):continue
        current=subprocess.run(['git','show',head+':'+path],cwd=REPO,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
        assert current.returncode!=0 or current.stdout==text.encode(),'Conflicting existing owned receipt: '+path
    plan={'base_head':head,'base_tree':tree,'files':files,'identities':[{'path':p,**binding(t.encode())}for p,t in files.items()],
      'status':'READY_FOR_EXACT_NONFORCED_COMPLETION_CAS','utc':utc,'scope':SCOPE,'source_core_unchanged':True}
    (ROOT/'publication/completion-upload.json').write_text(json.dumps(plan))
    print(json.dumps({'status':plan['status'],'head':head,'tree':tree,'files':len(files),'completion_sha256':binding((ROOT/'completion.json').read_bytes())['sha256']}))

if __name__=='__main__':main()
