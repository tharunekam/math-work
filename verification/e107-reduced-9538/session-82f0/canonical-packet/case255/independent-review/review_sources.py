"""Independent Case255 documentation-only review, sess-20261211-2255-82f0.

No Lean, workflow, Git mutation, original-source edit, or candidate edit.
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
ROOT=REPO/'verification/e107-reduced-9538/session-82f0/canonical-packet/case255'
OUT=ROOT/'independent-review'
PREFLIGHT=Path('/workspace/scratch/91ecf0fdc17d/e107-fullpacket-preflight-82f0')
SESSION='sess-20261211-2255-82f0'
BASE='b6e1c930043bbd5dbd883a7db46735e5ce6b2135'
CLAIM='93bae7564d89d4fcd2f2977207dbe070b4e219d4'
PINS={
    'Quadrant':('reduction00',84,'4c340ec18eed26433b2c1cfd0bc637bac828cf9c5afe58f1b67f888e01236f47'),
    'Intermediate':('reduction02',90,'c08e061807db83911cc7b5e4e28be4c17ebe4cb711139fa395bd74e3aa1d197e'),
    'Leaf':('leaf05',96,'4f1b2a558bcef73bea8f8cc6dfc2b4d72c3d5dcecbfeb0152f7c831674df879f'),
}

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def row(p):return {'path':str(p.relative_to(REPO)),**fp(p.read_bytes())}
def git(*args):
    return subprocess.run(['git',*args],cwd=REPO,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},capture_output=True,check=True).stdout

claim=json.loads(git('show',CLAIM+':verification/e107-reduced-9538/session-82f0/canonical-packet/case255/claim.json'))
assert claim['session_id']==SESSION and claim['status']=='CLAIMED_PREPARATION_ONLY'
claims={x['id']:x for x in claim['lemma_rows']}
remote=json.loads((OUT/'remote-originals.json').read_bytes())
assert remote['ref']==BASE and remote['repository']=='tharunekam/math-work'
remote_by={x['id']:x for x in remote['sources']}
manifest_raw=(PREFLIGHT/'source-manifest.json').read_bytes()
assert fp(manifest_raw)['sha256']=='d7aa54f2ded720e4b9a18b2f5042006c090507c97bbfa52a674ae83ff45aa1b6'
manifest=json.loads(manifest_raw)
manifest_rows={x['source_path']:x for x in manifest['files']}
repair_raw=(ROOT/'source-repair/repair.json').read_bytes()
assert fp(repair_raw)['sha256']=='06525f890bc2da99e68388935b1e8ebf7967478f11cad0d6cc97e9ff69f1bea7'
repair=json.loads(repair_raw);assert repair['claim_commit']==CLAIM
repairs={x['id']:x for x in repair['source_rows']}
records=[]
for name,(identifier,offset,sha) in PINS.items():
    c=claims[identifier];old=(PREFLIGHT/'representatives'/f'{identifier}.lean').read_bytes()
    new_path=REPO/c['owned_copy'];new=new_path.read_bytes()
    old_fp={k:c[k] for k in ('bytes','sha256','git_blob')}
    assert fp(old)==old_fp
    m=manifest_rows[c['source_path']]
    assert {k:m[k] for k in ('bytes','sha256','git_blob')}==old_fp
    native=git('ls-tree',BASE,'--',c['source_path']).decode().strip()
    assert native==f"100644 blob {c['git_blob']}\t{c['source_path']}"
    original_native=git('ls-tree',BASE,'--',c['original_source_path']).decode().strip()
    assert original_native==f"100644 blob {c['git_blob']}\t{c['original_source_path']}"
    if identifier in remote_by:
        r=remote_by[identifier]
        assert r['encoding']=='base64' and r['sha']==c['git_blob']
        assert base64.b64decode(r['content'])==old
        retrieval='Independently fetched exact b6 source bytes through GitHub connector; native original and copied-path tree IDs match.'
    else:
        assert git('cat-file','blob',c['git_blob'])==old
        retrieval='Native exact original blob read; original and copied-path tree IDs match.'
    assert new[offset:offset+1]==b'!' and new[:offset]+new[offset+1:]==old
    assert fp(new)['sha256']==sha and len(new)==len(old)+1
    assert new[offset-2:offset+1]==b'/-!' and old[offset-2:offset]==b'/-'
    assert new.count(b'No external computation is an axiom.')==old.count(b'No external computation is an axiom.')==1
    assert fp(new)==repairs[identifier]['repaired']
    assert re.findall(rb'^import ([A-Za-z0-9_.]+)\s*$',new,re.M)==[s.encode() for s in c['imports']]
    if identifier=='reduction00':
        assert 'def H1 : Prop := ∀ i : Nat, 0 ≤ i → i < 163 → RawRefuted i'.encode() in new
        assert 'def H2 : Prop := \u2200 i : Nat, 163 \u2264 i \u2192 i < 256 \u2192 RawRefuted i'.encode() in new
    if identifier=='reduction02':
        for k,lo,hi in [(1,163,222),(2,222,255),(3,255,256)]:
            assert f'def H{k} : Prop := \u2200 i : Nat, {lo} \u2264 i \u2192 i < {hi} \u2192 RawRefuted i'.encode() in new
    if identifier=='leaf05':
        assert b'have eq : i = 255 := by omega' in new and new.count(b'by decide +kernel')==2
    records.append({'id':identifier,'owned_source':row(new_path),'original':old_fp,
                    'original_source_path':c['original_source_path'],'copied_source_path':c['source_path'],
                    'native_tree_binding':native,'native_original_tree_binding':original_native,
                    'original_byte_retrieval':retrieval,'bang_offset':offset,'inverse_exact':True,
                    'proof_types_data_imports_and_all_credits_unchanged':True})

root_path=REPO/'lemmas/E107Session82f0/Prototype/Root.lean'
root=root_path.read_bytes()
assert fp(root)['sha256']=='e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08'
assert git('show','2720cdf5de5da3114b8afa16fbe5079000549311:lemmas/E107Session82f0/Prototype/Root.lean')==root
report={'schema':'e107-case255-independent-source-review-v1','session':SESSION,
        'observed_utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_SOURCE_REVIEW_ONLY',
        'claim_commit':CLAIM,'original_source_commit':BASE,'reviewer':'/root/audit_upstream_prs',
        'root_repair_record':row(ROOT/'source-repair/repair.json'),
        'full_source_manifest_sha256':fp(manifest_raw)['sha256'],
        'remote_original_byte_evidence':row(OUT/'remote-originals.json'),
        'sources':records,'read_only_root':row(root_path),
        'mathematical_scope':{
            'quadrant':'Conditional [0,256) split into [0,163) and [163,256).',
            'intermediate':'Conditional [163,256) split into [163,222), [222,255), and [255,256).',
            'leaf':'Only case i=255; exact original trace start/extend/finalize and two decide +kernel witnesses.',
            'remaining_hypotheses':'The other range premises remain explicit; no full quadrant or registered H2 completion.'},
        'comment_policy':'The original credit sentence containing the word axiom is preserved byte-for-byte; it is not a declaration.',
        'new_lean_execution':False,'new_acceptance':False,'full_990_claim':False,
        'registered_H2_proved':False,'publication_performed':False}
(OUT/'source-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
staging={'session':SESSION,'status':'CASE255_INDEPENDENT_SOURCE_REVIEW_ONLY',
         'files':[row(OUT/'remote-originals.json'),row(Path(__file__).resolve()),row(OUT/'source-review.json')]}
(OUT/'source-review-staging.json').write_text(json.dumps(staging,indent=2,sort_keys=True)+'\n')
print(json.dumps({'review':row(OUT/'source-review.json'),'manifest':row(OUT/'source-review-staging.json')},sort_keys=True))
