"""Finish the previously unprojected part of the one shared Campbell j-invariant."""
import json,gzip
from origins import HERE,BASE
from follow import search

folder=BASE/'fixed-j-origin'
old={}
for name in ('low32.jsonl.gz','mid128.jsonl.gz','mid512.jsonl.gz','high-anchored.jsonl.gz'):
    for l in gzip.open(folder/name,'rt'):
        z=json.loads(l)
        if z['ratio'] in ('104/125','21/125') and z['abc'][0]<=1024 and 'marks' in z:
            old[tuple(z['abc'])]=name,z['marks']
with gzip.open(HERE/'shared-class-pell.jsonl.gz','wt',compresslevel=6) as fp:
    for line in gzip.open(folder/'independent-replay.tsv.gz','rt'):
        B,C,a,b,c,*known=map(int,line.split())
        if C!=125 or B not in (21,104) or a>1024:continue
        abc=(a,b,c)
        if abc in old:
            name,marks=old[abc]
            r=dict(abc=abc,status='inherited',prior='fixed-j-origin/'+name,marks=[[x,y] for x,y in marks if x<=10**100])
        else:r=search(abc,10**100,30000)
        if 'marks' in r:
            assert [x for x,y in r['marks'] if x<=(1024 if a<=128 else 16384)]==known
        print(json.dumps(r,separators=(',',':')),file=fp)
