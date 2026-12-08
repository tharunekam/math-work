#!/usr/bin/env python3
"""Replay the FIVE-path partial archives offline, not a live census."""
import gzip, hashlib, json, sys, zipfile
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def key(x): return (x['number'], x['base'], x['head'])
def rows(z, n): return [json.loads(x) for x in gzip.decompress(z.read(n)).splitlines()]
def index(xs):
    d = {key(x): x for x in xs}
    assert len(d) == len(xs)
    return d
digests = ['3cff65f318590208559a67b38efbef86919b8514af93876a802a112df8a97369', '10b64ca595b26c4ea89803656b48c26f8c4f4bc2b8d1b51ba9e3f84a5f010fe6']
assert len(sys.argv) == 3
for f, h in zip(sys.argv[1:], digests): assert sha(Path(f).read_bytes()) == h
with zipfile.ZipFile(sys.argv[1]) as z0, zipfile.ZipFile(sys.argv[2]) as z:
    reports = [json.loads(t.read('report.json')) for t in (z0,z)]
    r0,r = reports
    assert r['resumed_artifact'] == 16019927394 and r['resumed_digest'] == digests[0]
    assert r0['targets'] == r['targets'] and len(r['targets']) == 5
    for t, rep in zip((z0,z), reports):
        assert t.testzip() is None
        assert sha(gzip.decompress(t.read('versions.jsonl.gz'))) == rep['rows_sha256']
        assert not rep['scan_complete']
        assert not rep['hits'] and not rep['unresolved_versions']
    a,b = [rows(t,'versions.jsonl.gz') for t in (z0,z)]
    c,d = rows(z,'observations.partial.jsonl.gz'), rows(z,'open-observed-this-pass.jsonl.gz')
    A,B,C,D = map(index,(a,b,c,d))
    assert (len(A),len(B),len(C),len(D)) == (80,360,300,360)
    assert A.keys() <= B.keys() and all(B[k]==v for k,v in A.items())
    assert C.keys() <= B.keys() and all(B[k]==v for k,v in C.items())
    assert D.keys()==B.keys() and all(x['resolved'] for x in d)
    assert all(set(x['entries'])==set(r['targets']) and all(v is None for v in x['entries'].values()) for x in a+b)
    assert sha(gzip.decompress(z.read('open-observed-this-pass.jsonl.gz'))) == r['open_metadata_this_pass']['uncompressed_sha256']
    ck=z.read('open-checkpoint.json')
    assert sha(ck)==r['checkpoint_sha256']
    pages=json.loads(ck)['pages']['open']
    pos=0
    cursor=None
    for i,p in enumerate(pages,1):
        assert p['page']==i and p['after']==cursor and p['observations']==p['roster_size']==100
        chunk=c[pos:pos+p['observations']]
        assert list(key(chunk[0]))==p['first_version'] and list(key(chunk[-1]))==p['last_version']
        pos+=p['observations']
        cursor=p['next']
    assert len(pages)==3 and pos==len(c) and cursor
    assert len({x['head'] for x in b})==len({x['number'] for x in b})==360
    print(json.dumps({'baseline_versions':len(A),'successor_versions':len(B),'retained_baseline_versions':len(A.keys()&B.keys()),'new_distinct_versions':len(B.keys()-A.keys()),'committed_page_observations':len(C),'partial_page_versions':len(B.keys()-C.keys()),'metadata_versions':len(D),'completed_pages':len(pages),'path_entries_all_null':len(B)*len(r['targets']),'complete':False},indent=2))
