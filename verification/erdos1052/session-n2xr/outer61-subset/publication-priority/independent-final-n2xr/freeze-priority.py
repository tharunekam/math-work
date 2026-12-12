#!/usr/bin/env python3
"""Freeze the existing bounded observations; makes no network requests."""
from pathlib import Path
import datetime, hashlib, json, zipfile

P=Path(__file__).resolve().parent
WORK=next(p for p in P.parents if p.name=='math-work')
SUBSET=P.parents[1]
TARGET='proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean'
def js(p):return json.loads(p.read_bytes())
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

raw=js(P/'canonical-fork-head-readbacks.json')
reads={r['key']:r for r in raw['rows']}
base=reads['main']['response']['object']['sha']
assert base=='54b88cba3cae8ec657b680a036f6e864cd9cc16f'
assert reads['canonical_commit']['response']['sha']==base
assert reads['exact_target']['isError'] is True
assert reads['exact_target']['response']['error_code']=='NOT_FOUND'
assert str(reads['exact_target']['response']['error_data']['status'])=='404'
parent=reads['prerequisite']['response']['content'].encode()
assert fp(parent)=={'bytes':15097,'sha256':'543d1364b0a4daab0a494fbdac997ac45070211c92eb01c2adbbc0e1f04d5d25','git_blob':'a85f570615805b4f734d39b1c2969d3d8f81d114'}
root=reads['canonical_root']['response'];assert root['truncated'] is False
assert root['sha']==reads['canonical_commit']['response']['tree']['sha']
entries={r['path']:r for r in root['tree']}
assert entries['tools']['sha']=='83f9c965455be41ed173b8ee5ab2ce9eae341a31'
assert entries['data']['sha']=='5830d85bc1e58a2bf0ed553f725d1fe3efd1589d'
identities=js(P/'identity-tree-readbacks.json')
assert identities['tools']['sha']==entries['tools']['sha'] and identities['tools']['truncated'] is False
assert identities['data']['sha']==entries['data']['sha'] and identities['data']['truncated'] is False
catalog=next(x for x in identities['data']['tree'] if x['path']=='catalog.json')
assert catalog['sha']=='9c9b1d20803851094031450fef9edfa7c1ff393a'
tools={x['path']:x for x in identities['tools']['tree']}
critical={'check.sh':'84414348e06261a37e47ac0973cc387e8e8ec182','lint.py':'1de1860775096b64aa201a05483e73a5b8309d61','proof_checkout.py':'a76434322d636a059bee6892d474ebcd23d03242','oma_guard.lean':'b706f59bb5a3532a0bbff16dc0ca4003d4095aa2','oma_stage.lean':'e0e6064c6c70e6e184a9186571a4a4131bfc128b'}
assert all(tools[k]['sha']==v for k,v in critical.items())
fork=reads['fork_commit']['response']
assert reads['fork']['response']['object']['sha']==fork['sha']=='5dd8a0aba524b192d578bdd835a4765744977a53'
assert fork['tree']['sha']=='05ca1320b99e68e147e58d29acb07ae4dd801ed0'
assert [r['sha'] for r in fork['parents']]==['3a940323db2da627117089ffd0895be86517d379']
assert reads['same_head_upstream']['response']==reads['same_head_fork']['response']==[]
native_path=P/'native-refresh-20261212T035123Z.json';native=js(native_path)
assert native['target_path']==TARGET and native['all_responses_valid'] is True
assert native['any_exact_filing_observed'] is False
for row in native['rows']:
 assert row['http']==200 and row['valid_exact_path_response'] is True and row['occupied']==[]
 assert hashlib.sha256(row['body'].encode()).hexdigest()==row['sha256']
 body=json.loads(row['body']);assert body['earliest']=={}
 if row['name']=='signed':assert body['enabled'] is True and body['live'] is True
parts=[js(P/f'pr-file-audit-part-{i}.json') for i in range(1,8)]
rows=[r for d in parts for r in d['rows']]
assert len(rows)==len({r['number'] for r in rows})==660
assert sum(len(r['filenames']) for r in rows)==997
for r in rows:
 assert r['before']['head']==r['after']['head'] and r['before']['base']==r['after']['base']
 assert len(r['filenames'])==r['before']['changed_files']==r['after']['changed_files']
 assert r['after']['state']=='open' and TARGET not in r['filenames'] and r['errors']==[]
 assert r['complete_stable'] is True
inventory=js(P/'selected-pr-inventory.json');summary=js(P/'pr-refresh-summary.json')
assert len(inventory['updated_rows'])==576 and len(inventory['prior88_revalidation'])==84
assert {r['number'] for r in inventory['updated_rows']+inventory['prior88_revalidation']}=={r['number'] for r in rows}
prior=js(P.parent/'recent-pr-file-audit.json')
assert len(prior['rows'])==88 and sum(len(r['filenames']) for r in prior['rows'])==115
assert all(r['pr'] in {x['number'] for x in rows} for r in prior['rows'])
body_path=SUBSET/'publication/pr-body-final.md';title_path=SUBSET/'publication/pr-title-final.txt'
body=body_path.read_bytes();title=title_path.read_bytes()
assert fp(body)['git_blob']=='800186f0156ba4fd8414fa176af2440e1f9824c2'
assert title.decode().strip()=='[batch] Erdos1052: prove the finite prime-61 witness (Outer61 H2)'
review=js(WORK.parent/'e64-publication-review/continued-session/outer61-actualfork-review/independent-review.json')
assert review['review_status']=='PASS_AUTHENTICATED_ACTUAL_FORK_STOCK_ACCEPTANCE'
required=[TARGET,review['tested_commit'],review['tested_tree'],review['base_commit'],review['source_sha256'],review['source_git_blob'],review['zip_sha256'],review['receipt_sha256'],str(review['run_id']),str(review['job_id']),'1256.694420818','2,926','seven existing nonfatal warnings','TheBarLab','W43','W36','W114','W406','The full Erdős 1052 conjecture still has other obligations.']
assert all(x in body.decode() for x in required)
verdict=(SUBSET/'stock-run-48924923529/archive/verdict.json').read_bytes()
assert fp(verdict)['sha256']=='f91f6afd2ebb74e9518baf56f3e789dcdefc5da333434d5c1819d2e280c99ae7'
assert fp(verdict)['sha256'] in body.decode()
body_review={'session_id':'sess-20261211-2304-n2xr','status':'PASS_FINITE_SCOPE_ATTRIBUTION_AND_RECEIPT_FACTS','title':fp(title),'body':fp(body),
 'accepted_actual_fork_review':{'status':review['review_status'],'run':review['run_id'],'job':review['job_id'],'tested_commit':review['tested_commit']},
 'finite_scope_only':True,'source_declared_credits_preserved':['TheBarLab','W43','W36','W114','W406'],
 'warnings_disclosed':7,'raw_verdict':fp(verdict),'raw_receipt_sha256':review['receipt_sha256'],
 'limits':['Source-declared attribution was checked against preserved source comments and finite proof structure; this is not an independent historical authorship investigation.','Body review does not itself create a PR or establish a merge.']}
save(P/'publication-body-review.json',body_review)
findings={'schema':'outer61-final-bounded-priority-review-v1','session_id':'sess-20261211-2304-n2xr','reviewer':'/root/submission_review',
 'frozen_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_NO_OBSERVED_EXACT_CONFLICT_WITHIN_BOUNDED_COVERAGE','target':TARGET,
 'canonical':{'commit':base,'ref_observed_utc':reads['main']['completed_utc'],'exact_target_status':404,'exact_target_observed_utc':reads['exact_target']['completed_utc'],
 'registered_parent':fp(parent),'tools_tree':entries['tools']['sha'],'data_tree':entries['data']['sha'],'catalog_blob':catalog['sha'],
 'critical_tools':critical,'all_identity_objects_equal_accepted_base':True,'accepted_base':'3a940323db2da627117089ffd0895be86517d379'},
 'fork':{'repository':'tharunekam/open-math-agents','branch':'submission/erdos1052-outer61-sess-20261211-2304-n2xr','commit':fork['sha'],'tree':fork['tree']['sha'],
 'sole_parent':fork['parents'][0]['sha'],'ref_observed_utc':reads['fork']['completed_utc'],'matches_accepted_replay':True},
 'all_state_same_head_prs':{'upstream_count':0,'fork_count':0,'upstream_observed_utc':reads['same_head_upstream']['completed_utc'],'fork_observed_utc':reads['same_head_fork']['completed_utc']},
 'native_views':{'observed_utc':native['observed_utc'],'all_valid':True,'exact_matches':[],
 'snapshots':[{'name':r['name'],'http':r['http'],'completed_utc':r['completed_utc'],'as_of':r.get('snapshot_as_of'),'age_seconds_at_completion':r.get('snapshot_age_seconds_at_completion')} for r in native['rows']]},
 'bounded_pr_refresh':summary,'pr_body_review':fp((P/'publication-body-review.json').read_bytes()),
 'authoritative_limits':['No exact competing proof or same-head filing was observed in the stated observations. This is not a complete historical all-author absence claim.',
 'Six updated-descending roster pages were read nonatomically. Their movement can create overlaps or omissions; subsequent updates and creations are outside the fixed observations.',
 'Pending views report cached asOf data. HTTP response freshness does not make that snapshot live.',
 'The canonical proof absence is established at the named immutable commit; this evidence does not assert that a moving main ref can never advance.',
 'No proof, workflow, queue entry, PR, fork ref or shared claim was mutated by this reviewer. The authorized isolated evidence checkpoint is separate from publication.']}
save(P/'final-findings.json',findings)
raw_names=['canonical-fork-head-readbacks.json','identity-tree-readbacks.json',native_path.name,'selected-pr-inventory.json']
raw_names += [f'updated-roster-page-{i}.json' for i in range(1,7)]
raw_names += [f'pr-file-audit-part-{i}.json' for i in range(1,8)]
members=[{'path':n,**fp((P/n).read_bytes())} for n in sorted(raw_names)]
archive=P/'raw-evidence.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for row in members:
  info=zipfile.ZipInfo(row['path'],date_time=(1980,1,1,0,0,0));info.create_system=3
  info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED
  z.writestr(info,(P/row['path']).read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(archive) as z:
 assert z.testzip() is None and z.namelist()==[r['path'] for r in members]
 for row in members:assert fp(z.read(row['path']))=={k:row[k] for k in ['bytes','sha256','git_blob']}
save(P/'raw-evidence-index.json',{'schema':'outer61-deterministic-raw-evidence-index-v1','session_id':'sess-20261211-2304-n2xr','archive':fp(archive.read_bytes()),
 'member_count':len(members),'expanded_bytes':sum(r['bytes'] for r in members),'members':members,
 'archive_policy':'Sorted names; ZIP_DEFLATED level9; fixed1980-01-01 timestamps; regular100644 files; every decompressed member verified byte-for-byte. Originals remain locally intact.'})
print(json.dumps({'status':findings['status'],'prs':660,'filenames':997,'raw_archive':fp(archive.read_bytes()),'raw_members':len(members)},indent=2))
