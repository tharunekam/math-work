#!/usr/bin/env python3
"""Read-only independent review of the immutable committed Outer61 intake."""
from pathlib import Path
import datetime, hashlib, json

ROOT=Path('/workspace/scratch/68e06c5b6da3')
HERE=Path(__file__).resolve().parent
P=ROOT/'math-work/verification/erdos1052/session-n2xr/outer61-subset'
TARGET='proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean'
COMMIT='7dfa3cc9f4bc47874bf93e9e542cbb84e2c8324c'
BASE='a298cbe7751a3657d21ce8ebccd1ac0d0d63fc7b'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def js(p):return json.loads(p.read_bytes())

prior=js(HERE/'immutable-ready-readback.json')
assert prior['ref']==BASE and not prior['result'].get('isError')
before=prior['result']['structuredContent']['content'].encode()
assert fp(before)['git_blob']==prior['result']['structuredContent']['sha']=='2bb7ebbb2327a0707782fc502fbd55005b952fe8'
actual=js(HERE/'immutable-actual-intake-readbacks.json')
assert actual['commit']==COMMIT
first={r['key']:r for r in actual['first']}
assert all(not r['isError'] for r in first.values())
commit=json.loads(first['commit']['result']['content'])
compare=json.loads(first['compare']['result']['content'])
assert commit['sha']==COMMIT and [p['sha'] for p in commit['parents']]==[BASE]
assert commit['tree']['sha']=='ab4865be3c98495668b87323a6be568cc1950ab9'
assert compare['total_commits']==1 and len(compare['files'])==6
ready=first['ready']['result'];after=ready['content'].encode()
assert fp(after)['git_blob']==ready['sha']=='3f814f0ba38ca46ef363d8b723f6a372d5cf8030'
a=json.loads(before);b=json.loads(after)
assert len(a['files'])==160 and len(b['files'])==161
assert not any(x['path'].lower()==TARGET.lower() for x in a['files'])
matches=[x for x in b['files'] if x['path'].lower()==TARGET.lower()]
assert len(matches)==1
entry=matches[0]
assert set(entry)=={'path','source','sha256','receipt','receipt_sha256'} and entry['path']==TARGET
assert [x for x in b['files'] if x is not entry]==a['files']
assert {k:v for k,v in a.items() if k!='files'}=={k:v for k,v in b.items() if k!='files'}
prefix=0
while prefix<len(before) and before[prefix]==after[prefix]:prefix+=1
suffix=0
while suffix<len(before)-prefix and before[-1-suffix]==after[-1-suffix]:suffix+=1
assert prefix+suffix==len(before)
end=len(after)-suffix if suffix else len(after)
insertion=after[prefix:end]
assert after[:prefix]+after[end:]==before
files={x['path']:x for x in actual['files']}
file_fps={}
for path,row in files.items():
 assert not row['isError']
 raw=row['result']['content'].encode();ident=fp(raw)
 assert ident['git_blob']==row['result']['sha']==row['expected_blob']
 assert next(x['sha'] for x in compare['files'] if x['filename']==path)==ident['git_blob']
 file_fps[path]=ident
source=files[entry['source']]['result']['content'].encode()
verdict_raw=files[entry['receipt']]['result']['content'].encode()
assert fp(source)=={'bytes':457496,'sha256':'e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978','git_blob':'89999144a3303ebbb0bb440a00663fa657407a03'}
assert fp(verdict_raw)=={'bytes':2976,'sha256':'f91f6afd2ebb74e9518baf56f3e789dcdefc5da333434d5c1819d2e280c99ae7','git_blob':'7cfadfa7d61eb61c3c42894aab69fc1ba269d388'}
assert entry['sha256']==fp(source)['sha256'] and entry['receipt_sha256']==fp(verdict_raw)['sha256']
verdict=json.loads(verdict_raw)
assert verdict['file']==TARGET and verdict['verdict']=='accepted' and verdict['ok'] is True and verdict['errors']==[]
assert verdict['problem']==Path(TARGET).stem and verdict['theorem']=='OMA.solution'
archive=P/'stock-run-48924923529/archive'
archived={fp(p.read_bytes())['sha256']:p for p in archive.rglob('*') if p.is_file()}
assert source==archived[entry['sha256']].read_bytes()
assert verdict_raw==archived[entry['receipt_sha256']].read_bytes()
wrapper_path='verification/oma-publication/handoffs/session-n2xr-outer61-actual-receipt.json'
wrapper=files[wrapper_path]['result']['content'].encode()
assert fp(wrapper)['git_blob']=='ff4e62db4ce97851d23492cccace6eb75ddd38a1'
assert fp(wrapper)['sha256']=='ca9ebefa13155ccf584ff4295c07b56dc0bf7e80a948a99fba5823857e6093f5'
assert wrapper==archived[fp(wrapper)['sha256']].read_bytes() and wrapper!=verdict_raw
handoff_path='verification/oma-publication/handoffs/session-n2xr-outer61.json'
handoff=json.loads(files[handoff_path]['result']['content'])
assert handoff['intake_entry']==entry and handoff['source_git_blob']==fp(source)['git_blob']
assert handoff['submission_commit']=='5dd8a0aba524b192d578bdd835a4765744977a53'
assert handoff['submission_tree']=='05ca1320b99e68e147e58d29acb07ae4dd801ed0'
assert handoff['canonical_base']=='3a940323db2da627117089ffd0895be86517d379'
assert handoff['actual_fork_accepted_run']==48924923529 and handoff['actual_fork_accepted_job']==150472963785
assert handoff['actual_stock_exit_code']==0 and handoff['full_erdos1052_proved'] is False
assert handoff['upstream_pr'] is None and handoff['signed_filing'] is None and handoff['upstream_merged'] is False
assert handoff['publishing_owner'] is None and handoff['status']=='READY_FOR_PUBLISH'
assert 'withdraw this exact intake row first' in handoff['next_action']
body_path='verification/oma-publication/handoffs/session-n2xr-outer61-pr-body.md'
assert files[body_path]['result']['content'].encode()==(P/'publication/pr-body-final.md').read_bytes()
accepted_review=ROOT/'e64-publication-review/continued-session/outer61-actualfork-review/independent-review.json'
review=js(accepted_review)
assert review['review_status']=='PASS_AUTHENTICATED_ACTUAL_FORK_STOCK_ACCEPTANCE' and review['official_exit_code']==0
assert review['official_verdict']==verdict
report={'schema':'outer61-independent-committed-intake-review-v1','session_id':'sess-20261211-2304-n2xr',
 'reviewer':'/root/submission_review','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'PASS_EXACT_COMMITTED_INTAKE_SOURCE_VERDICT_AND_UNIQUENESS',
 'repository':'tharunekam/math-work','commit':COMMIT,'sole_parent':BASE,'tree':commit['tree']['sha'],
 'changed_paths':[{k:r[k] for k in ['filename','sha','status','changes']} for r in compare['files']],
 'manifest_before':fp(before),'manifest_after':fp(after),'before_entries':160,'after_entries':161,
 'exact_target_previously_absent':True,'exact_target_entry_count':1,'entry':entry,
 'all_existing_160_entries_preserved':True,'all_other_manifest_fields_preserved':True,
 'paired_submission_count':len(b['paired_submissions']),'submission_group_count':len(b['submission_groups']),
 'byte_insertion':{'offset':prefix,'bytes':len(insertion),'newline_count':insertion.count(b'\n'),'inverse_restores_every_original_byte':True},
 'complete_immutable_file_readbacks':file_fps,'source_equals_accepted_actual_archive':True,
 'intake_receipt_is_official_raw_accepted_verdict':True,'intake_receipt_is_not_wrapper':True,
 'separate_wrapper_equals_accepted_archive':True,'independent_accepted_review':fp(accepted_review.read_bytes()),
 'finite_scope':handoff['proof_scope'],'full_erdos1052_proved':False,
 'handoff_status':handoff['status'],'handoff_intake_status':handoff.get('intake_entry_status'),
 'same_target_duplicate_prevention':handoff['next_action'],
 'limits':['This verifies a committed ready-manifest intake, not automatic publisher execution, signed filing, an upstream PR, merge, or leaderboard credit.',
 'Uniqueness here is exact target uniqueness in the observed manifest transition. The separately preserved priority audit is bounded and is not a global historical absence proof.',
 'No source, manifest, claim, workflow, run or remote ref was mutated by this reviewer.']}
(HERE/'independent-intake-review.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'commit':COMMIT,'entries':[160,161],'changed_paths':6,'inserted_bytes':len(insertion),'inserted_newlines':insertion.count(b'\n'),'source_blob':fp(source)['git_blob'],'verdict_blob':fp(verdict_raw)['git_blob']},indent=2))
