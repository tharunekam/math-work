"""Independent Case373 source review for sess-20261211-2255-82f0.

No candidate/original edits, Git mutation, workflow, or Lean execution.
"""
from pathlib import Path
from datetime import datetime, timezone
import base64
import hashlib
import json
import os
import re
import subprocess

REPO=Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
ROOT=REPO/'verification/e107-reduced-9538/session-82f0/canonical-packet/case373'
OUT=ROOT/'independent-review'
PREFLIGHT=Path('/workspace/scratch/91ecf0fdc17d/e107-case373-preflight-82f0')
FULL=Path('/workspace/scratch/91ecf0fdc17d/e107-fullpacket-preflight-82f0/source-manifest.json')
SESSION='sess-20261211-2255-82f0'
BASE='b6e1c930043bbd5dbd883a7db46735e5ce6b2135'
CLAIM='4ef5ed8f2cc297a157873d01b5d00059ccdeac55'
PINS={
    'reduction03':(84,'515a5c39f306e3d02c6e28c15a724c78b9970126afb724c20f0b3b988e188386'),
    'reduction05':(90,'6afc58b4d4b55da7d2bad369bf4dd1e49a19269afde61febdbeb7302c1e2cf4f'),
    'leaf12':(96,'36743a90d34295d2f0fa1fe9b1b1cdd4fccd6c1399b2b74a300aaf1fa978e9b2'),
}

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def record(p):return {'path':str(p.relative_to(REPO)),**fp(p.read_bytes())}
def git(*args):
    return subprocess.run(['git',*args],cwd=REPO,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},capture_output=True,check=True).stdout

claim=json.loads(git('show',CLAIM+':verification/e107-reduced-9538/session-82f0/canonical-packet/case373/claim.json'))
assert claim['session_id']==SESSION and claim['full_990_claimed'] is False and claim['publishing_claimed'] is False
assert [x['hypothesis_count'] for x in claim['lemma_rows']]==[4,3,0]
remote=json.loads((OUT/'remote-originals.json').read_bytes())
assert remote['ref']==BASE and remote['repository']=='tharunekam/math-work'
remote_by={x['id']:x for x in remote['sources']}
assert fp(FULL.read_bytes())['sha256']=='d7aa54f2ded720e4b9a18b2f5042006c090507c97bbfa52a674ae83ff45aa1b6'
manifest={x['source_path']:x for x in json.loads(FULL.read_bytes())['files']}
repair_path=ROOT/'source-repair/repair.json'
assert fp(repair_path.read_bytes())['sha256']=='8b149a9bf6e5d462b512d8cb892170daaaca62133bd4a888b7d3baf9cb0365ab'
repair=json.loads(repair_path.read_bytes());assert repair['claim_commit']==CLAIM
repairs={x['id']:x for x in repair['source_rows']}
rows=[]
for c in claim['lemma_rows']:
    identifier=c['id'];offset,sha=PINS[identifier]
    original=(PREFLIGHT/'originals'/f'{identifier}.lean').read_bytes()
    source_path=REPO/c['owned_copy'];source=source_path.read_bytes()
    expected={k:c[k] for k in ('bytes','sha256','git_blob')}
    assert fp(original)==expected
    assert {k:manifest[c['source_path']][k] for k in ('bytes','sha256','git_blob')}==expected
    bindings=[]
    for name in ('source_path','original_source_path'):
        actual=git('ls-tree',BASE,'--',c[name]).decode().strip()
        assert actual==f"100644 blob {c['git_blob']}\t{c[name]}"
        bindings.append(actual)
    if identifier in remote_by:
        r=remote_by[identifier];assert r['encoding']=='base64' and r['sha']==c['git_blob']
        assert base64.b64decode(r['content'])==original
        retrieval='Independent exact-ref GitHub byte read plus native b6 original/copied-path tree identities.'
    else:
        assert git('cat-file','blob',c['git_blob'])==original
        retrieval='Native exact original blob and both original/copied-path tree identities.'
    assert source[offset-2:offset+1]==b'/-!' and source[:offset]+source[offset+1:]==original
    assert len(source)==len(original)+1 and fp(source)['sha256']==sha
    assert fp(source)==repairs[identifier]['repaired']
    assert source.count(b'No external computation is an axiom.')==original.count(b'No external computation is an axiom.')==1
    assert re.findall(rb'^import ([A-Za-z0-9_.]+)\s*$',source,re.M)==[i.encode() for i in c['imports']]
    public=[s for s in source.decode().splitlines() if s.startswith(('def H','theorem main','theorem OMA.solution'))]
    if identifier=='reduction03':
        for k,lo,hi in [(1,256,366),(2,366,376),(3,376,434),(4,434,512)]:
            assert f'def H{k} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i'.encode() in source
    if identifier=='reduction05':
        for k,lo,hi in [(1,366,371),(2,371,373),(3,373,376)]:
            assert f'def H{k} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i'.encode() in source
    if identifier=='leaf12':
        assert 'have alternatives : i = 373 ∨ i = 374 ∨ i = 375 := by omega'.encode() in source
        assert b'rcases alternatives with rfl | rfl | rfl' in source
        assert source.count(b'by decide +kernel')==71
        for i in (373,374,375):
            assert f'.refuted_iff_raw {i} '.encode() in source
            assert f'.trace_start {i} '.encode() in source and f'.trace_finalize {i} '.encode() in source
    rows.append({'id':identifier,'source':record(source_path),'original':expected,
                 'insertion_offset':offset,'exact_inverse':True,'native_tree_bindings':bindings,
                 'original_byte_retrieval':retrieval,'public_source_lines':public,
                 'all_code_data_proof_import_and_credit_bytes_unchanged':True})

root_path=REPO/'lemmas/E107Session82f0/Prototype/Root.lean'
root=root_path.read_bytes();assert fp(root)['sha256']=='e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08'
assert git('show','2720cdf5de5da3114b8afa16fbe5079000549311:lemmas/E107Session82f0/Prototype/Root.lean')==root
report={'schema':'e107-case373-independent-source-review-v1','session':SESSION,
    'observed_utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_SOURCE_REVIEW_ONLY',
    'claim_commit':CLAIM,'original_source_commit':BASE,'reviewer':'/root/audit_upstream_prs',
    'root_repair_record':record(repair_path),'full_manifest_sha256':fp(FULL.read_bytes())['sha256'],
    'remote_byte_evidence':record(OUT/'remote-originals.json'),'sources':rows,
    'readonly_accepted_root':record(root_path),
    'range_hypothesis_counts_including_root':[4,4,3,0],
    'mathematical_scope':{'quadrant':[256,512],'quadrant_partition':[[256,366],[366,376],[376,434],[434,512]],
                          'intermediate':[366,376],'intermediate_partition':[[366,371],[371,373],[373,376]],
                          'leaf_cases':[373,374,375],'leaf_decide_plus_kernel_witnesses':71,
                          'remaining_range_hypotheses_explicit':True},
    'comments':'The original credit sentence containing axiom remains unchanged and is not a declaration.',
    'new_lean_execution':False,'new_acceptance':False,'case373_launch_allowed_by_this_report':False,
    'all_990_canonical_leaves_proved':False,'registered_H2_proved':False,'publication_performed':False}
(OUT/'source-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
staging={'session':SESSION,'status':'CASE373_INDEPENDENT_SOURCE_REVIEW_ONLY',
         'files':[record(OUT/'remote-originals.json'),record(Path(__file__).resolve()),record(OUT/'source-review.json')]}
(OUT/'source-review-staging.json').write_text(json.dumps(staging,indent=2,sort_keys=True)+'\n')
print(json.dumps({'review':record(OUT/'source-review.json'),'manifest':record(OUT/'source-review-staging.json')},sort_keys=True))
