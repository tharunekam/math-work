#!/usr/bin/env python3
"""Compare the prepared and posted note with retained immutable acceptance evidence."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
P=Path(__file__).resolve().parent
def raw(n):return (P/n).read_bytes()
def js(n):return json.loads(raw(n))
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def need(ok,label):
    assert ok,label
    checks.append(label)
idx=js('retrieval-index.json')
for e in idx['captures']:
    if 'same_saved_file' in e:need(fp(raw(e['same_saved_file']))==e['pin'],'immutable linked receipt')
    else:
        need(fp(raw(e['path']))==e['saved'],'native file readback '+e['path'])
        if e['mode']=='text':need(e['saved']['git_blob']==e['api_blob'],'Git blob '+e['path'])
branch,commit,pr=map(js,['metadata/branch.json','metadata/branch-commit.json','metadata/pr.json'])
head='150fd22dab51f2b23cedb5ab2186a3e46c619079';author_head='95ee8ce5dc032809b82a1ca01462551615ef1a80'
need(branch['object']['sha']==commit['sha']==head,'initial immutable branch')
need(commit['committer']['date']=='2026-12-12T01:47:01Z','last observed activity')
need(pr['state']=='open' and pr['merged'] is False and pr['head']['sha']==author_head,'unchanged original open PR')
need(pr['user']['login']=='adammcarter' and pr['head']['repo']['full_name']=='adammcarter/open-math-agents','original author')
need(pr['comments']==pr['review_comments']==0 and js('metadata/comments.json')['comments']==[] and js('metadata/reviews.json')['reviews']==[],'zero pre-post discussion')
ledger=raw('SWARM_STATE.md').decode();prior=js('prior-handoff-status.json')
need('All l8f5 mathematical/verification claims on this branch are now released.' in ledger and
     'READY_FOR_EVIDENCE_POST_TO_EXISTING_PR(sess-20261211-2248-l8f5, 2026-12-12T01:45:59Z)' in ledger,'released explicit evidence handoff')
need(prior['connector_result']['http_status']==403 and prior['new_pr_needed'] is False,'historical posting capability blocker')
a=js('accepted/independent-audit.json');peer=js('accepted/peer-actual-review.json')
s=js('accepted/checker-evidence/summary.json');r=js('accepted/source-request.json');v=js('accepted/checker-evidence/verdict.json')
need(fp(raw('accepted/checker-evidence/summary.json'))['sha256']==a['summary_sha256']=='2ec73a68eaa441250be63aa66a04184c495bbf2b7d246943de59703903d7d959','retained actual summary identity')
need(fp(raw('accepted/source-check.py'))['sha256']==s['driver_sha256']=='ef051f3ef828c7564e292a96ac346f249c83eed9b0872881ce0a65e760f79f03','exact recorded driver')
need(fp(raw('accepted/source-request.json'))['sha256']==s['request_sha256']=='c10a4689d42b4f13538572849d0ac8deecb2f102f830089dbd1d6322ae2d5590','exact recorded request')
matched_checksums=[]
for line in raw('accepted/SHA256SUMS').decode().splitlines():
    digest,path=line.split('  ',1);f=P/'accepted'/path
    if f.is_file():
        need(fp(f.read_bytes())['sha256']==digest,'accepted checksum '+path);matched_checksums.append(path)
need(s['complete'] is True and s['failure'] is None and s['stock_accepted'] is True and a['stock_accepted'] is True
     and a['external_artifact_authenticated'] is True and peer['stock_exit_code']==0,'prior acceptance reports agree')
need(s['verdict']==v and fp(raw('accepted/checker-evidence/verdict.json'))['sha256']==s['verdict_sha256'],'raw original verdict')
need(v['ok'] is True and v['errors']==[] and v['verdict']=='accepted' and v['theorem']=='OMA.solution' and
     v['target']=='OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2' and v['file']=='proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean','exact theorem and target')
need(v['log']=="OMA guard: ok\nOMA_AUDIT_f18d141390cc88dcbf8e068b8e1126b5\n'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]",'actual guard nonce and recursive axioms')
proof={'bytes':382873,'git_blob':'e350c037ce7625606a1e9390ccf4ebed77fc4fdd','sha256':'f1e5ebcb7e90913d520ebd775c5cfadc2a20799092d3515a4d828a02b92a4e65'}
need(s['author_source']==proof and all(r['author'][k]==value for k,value in proof.items()),'accepted author source')
need(r['author']['commit']==author_head and r['author']['repository']==pr['head']['repo']['full_name'],'immutable source matches current head')
need(r['upstream']['commit']=='c402d45437f2f11cb720807e8a6cdc48af5c9553' and r['upstream']['tools_tree']=='0162c8146b04cd24bad4e8db44e56face36b9e58','explicit historical checker pin')
need(len(s['inputs_before'])==102 and s['inputs_before']==s['inputs_after'],'102 unchanged trusted inputs')
for row in r['upstream']['trusted_files']+r['canonical']:
    need(all(s['inputs_before'][row['path']][k]==row[k] for k in ['bytes','git_blob']),'request input '+row['path'])
source=raw('accepted/source-check.py').decode()
need('need(fingerprint(source) == expected_source, "Original author proof bytes differ")' in source and
     'need(fingerprint(source) == fingerprint(target) == expected_source, "The earlier author\'s source changed during stock checking")' in source,
     'original and copied proof explicitly checked before and after')
need(len(s['canonical_evidence'])==len(r['canonical'])==4,'four original canonical dependencies')
for row in r['canonical']:
    e=s['canonical_evidence'][row['module']]
    need(e['source_present'] is True and all(e['source'][k]==row[k] for k in ['bytes','sha256','git_blob']) and bool(e['objects']) and bool(e['lake_trace']),'canonical sources and objects '+row['module'])
cmd=s['stock_command']
need(cmd['argv']==['bash','tools/check.sh',r['author']['path'],'/home/runner/work/_temp/result/verdict.json'] and
     cmd['cwd']=='/home/runner/work/math-work/math-work/upstream' and cmd['exit_code']==0,'actual zero-exit stock invocation')
need(cmd['environment']=={'OMA_FC':'/home/runner/work/math-work/math-work/formal','OMA_NO_LOCAL_CHECKS':None},'ordinary stock environment')
need(r['execution']==s['execution_policy']=={'stock_options_unchanged':True,'stock_stage_timeout_seconds':60,'stock_build_timeout_seconds':1200,'stock_submission_timeout_seconds':1800,'outer_timeout_seconds':3600,'outer_kill_grace_seconds':30},'unchanged stock limits/options')
need(cmd['seconds']==a['stock_seconds']==peer['wall_seconds']==1594.128,'whole-command wall time')
for name in ['stderr','resources']:need(fp(raw('accepted/checker-evidence/stock.'+name))['sha256']==cmd[name+'_sha256'],'actual '+name+' digest')
need(raw('accepted/checker-evidence/stock.stderr').decode()=='check times: lint=0.65 prepare=0.14 stage=0.41 build=735.19 lean=857.68 audit=0.05 total=1594.12\n','exact actual stage times')
resources=raw('accepted/checker-evidence/stock.resources').decode()
need('\tMaximum resident set size (kbytes): 13439764\n' in resources and '\tExit status: 0\n' in resources,'whole-command peak RSS and exit')
need(s['runtime']['formal_commit']==r['runtime']['commit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and s['runtime']['mathlib_commit']==r['runtime']['mathlib_commit']=='0df444a360eaa60ab8c11dca51a86af692955474','formal and mathlib revisions')
need(s['runtime']['version']=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)','exact compiler identity')
run,jobs,arts=map(js,['metadata/accepted-run.json','metadata/accepted-jobs.json','metadata/accepted-artifacts.json'])
harness='b0a90f11ecddb5efa104d38fa3f1b9d457638b5c'
need((run['id'],run['run_attempt'],run['workflow_id'],run['head_sha'],run['status'],run['conclusion'])==(48909269434,1,450560522,harness,'completed','success'),'live original run identity')
need(jobs['total_count']==1 and len(jobs['jobs'])==1,'one original job');job=jobs['jobs'][0]
need((job['id'],job['run_id'],job['run_attempt'],job['head_sha'],job['status'],job['conclusion'])==(150420133342,48909269434,1,harness,'completed','success'),'live job identity')
need(all(x['status']=='completed' and x['conclusion']=='success' for x in job['steps']),'all hosted steps succeeded')
need(arts['total_count']==1 and len(arts['artifacts'])==1,'one original artifact');art=arts['artifacts'][0]
need((art['id'],art['size_in_bytes'],art['digest'],art['expired'],art['workflow_run']['head_sha'])==(16590480048,22200810,'sha256:c92dd68c317f3701012cbbe5b191c969d26b18f8de9a25601247b20f580721ab',False,harness),'live artifact identity without download')
comment=raw('COMMENT.md');comment_pin=fp(comment)
need(comment_pin=={'bytes':2293,'sha256':'a7579d6a28c73591081471f96c84cf10239eafa7199ff66d6840a5ca8b6b66d4','git_blob':'59becbe0453b6e486c0843cd64e9cb57de5ec419'},'exact original prepared note')
for text in [author_head,proof['sha256'],r['upstream']['commit'],r['runtime']['commit'],r['runtime']['mathlib_commit'],'382,873','1,594.128','735.19','857.68','13,439,764','22,200,810',str(art['id']),a['artifact_sha256'],'it does not assert an upstream merge','sess-20261211-2248-l8f5']:
    need(text in comment.decode(),'prepared claim is supported '+text)
need(s['publication_performed'] is False and s['merge_performed'] is False,'historical no-merge scope')
posted=js('metadata/posted-comment.json');after=js('metadata/posted-pr.json');timeline=js('metadata/posted-comments.json')['comments']
extra='\nEvidence delivered by '+chr(96)+'sess-20261214-0409-8738'+chr(96)+'; the existing PR head and absence of an earlier matching note were rechecked on 2026-12-14 UTC. The verification above remains the historical, pinned stock-checker result.\n'
need(posted['body'].encode()==comment+extra.encode()==raw('POSTED_COMMENT.md'),'exact prepared note plus only explicit delivery paragraph')
need(posted['id']==7690020341 and posted['user']['login']=='tharunekam' and posted['created_at']=='2026-12-14T06:40:13Z','independent posted-comment identity')
need(len(timeline)==1 and timeline[0]['id']==posted['id'] and timeline[0]['body']==posted['body'],'single matching conversation entry')
need(after['state']=='open' and after['merged'] is False and after['head']['sha']==author_head and after['comments']==1 and after['review_comments']==0,'post-delivery PR state unchanged')
need(fp(raw('POSTED_COMMENT.md'))=={'bytes':2514,'sha256':'9c159f695b88f60107aba9813df826db34bec69752b00efaa4dffbee7693a5c6','git_blob':'3e52d17dc6045090640838def93e4230de8c7319'},'exact posted body digest')
report={
 'schema':'a325480-evidence-note-and-post-independent-review-v1','session':'sess-20261214-0409-8738','reviewer':'/root/audit_prs',
 'observed_at_utc':datetime.now(timezone.utc).isoformat(),'status':'PASS: prepared note accurate; parent delivery independently authenticated','checks':len(checks),
 'branch_before_parent_claim':{'name':'swarm/problem-oeis-a325480','head':head,'last_owner':'sess-20261211-2248-l8f5','last_owner_activity_utc':commit['committer']['date'],'scope_ready_and_released':True,'fresh_evidence_post_owner_at_snapshot':None},
 'existing_pr':{'url':after['html_url'],'number':227235,'state':'open','merged':False,'author':'adammcarter','head_repository':'adammcarter/open-math-agents','head':author_head,'comments_before':0,'comments_after':1,'review_comments':0,'reviews_before':0,'mergeable_at_initial_read':pr['mergeable'],'mergeable_state_at_initial_read':pr['mergeable_state']},
 'prepared_note':{'repository_path':'verification/a325480/session-l8f5/pr227235-evidence-handoff/COMMENT.md',**comment_pin,'revision_needed':False,'verification_credit':'sess-20261211-2248-l8f5'},
 'posted_comment':{'url':posted['html_url'],'id':posted['id'],'author':posted['user']['login'],'created_at':posted['created_at'],**fp(raw('POSTED_COMMENT.md')),'original_note_exactly_preserved':True,'only_addition':extra,'delivered_by_parent':True,'reviewer_posted_nothing':True},
 'accepted_receipt':{'author_source':proof,'checker_base':r['upstream']['commit'],'tools_tree':r['upstream']['tools_tree'],'run':48909269434,'attempt':1,'workflow':450560522,'job':150420133342,'harness_commit':harness,'artifact':16590480048,'artifact_bytes':22200810,'artifact_sha256':a['artifact_sha256'],'verdict':'accepted','exit_code':0,'target':v['target'],'axioms':s['axioms'],'trusted_inputs_unchanged':102,'canonical_dependencies':4,'wall_seconds':1594.128,'canonical_build_seconds':735.19,'candidate_seconds':857.68,'whole_command_peak_rss_kib':13439764,'runtime':r['runtime'],'receipt_commit':'02992d62f8624ec0cbdf91f48beda94b970da6c1','linked_receipt_readme':fp(raw('accepted/README.md')),'raw_summary':fp(raw('accepted/checker-evidence/summary.json')),'retained_checksum_entries_checked':matched_checksums},
 'conclusion':'The note adds supported historical stock-acceptance evidence to the original author filing. Independent API reads confirm the exact note plus the parent delivery paragraph is now present once. Root can record this URL and release only the evidence-post support scope.',
 'ownership':'Adammcarter retains mathematical authorship and existing filing priority. This review transfers no original proof, publication, or older branch ownership.',
 'historical_blocker':{'http_status':403,'message':'Resource not accessible by integration','resolution_observed':'Parent-delivered comment is now independently visible through both direct comment API and PR timeline.'},
 'limitations':['Acceptance remains pinned to c402d454; no new check against current upstream main was performed or claimed.','Stock retains at most the last 6000 internal Lean-log characters; complete outer streams are retained.','No separate leanchecker or upstream CI execution is inferred.','The existing accepted artifact was not downloaded or reauthenticated from ZIP in this review; its preserved raw receipts, prior authentication reports and live metadata were compared.','The exact immutable PR head binds the accepted original proof; its large body was not redownloaded.','Initial PR mergeability was null/unknown, which is not evidence of a conflict.'],
 'reviewer_actions':{'claims':False,'git_mutations':False,'posting':False,'artifact_downloads':False,'Lean_runs':False,'primary_auditor_runs':False},
 'review_script':fp(Path(__file__).read_bytes())
}
(P/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');(P/'checks.json').write_text(json.dumps(checks,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'report':fp(raw('report.json')),'posted_comment':fp(raw('POSTED_COMMENT.md'))},sort_keys=True))
