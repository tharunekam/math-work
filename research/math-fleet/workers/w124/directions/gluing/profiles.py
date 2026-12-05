"""Classify projected direction-triple multiplicities on six fibres."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re
root=Path(__file__).resolve().parent
points=tuple(range(6));tri=list(combinations(points,3));slot={t:i for i,t in enumerate(tri)}
opposite=[slot[tuple(i for i in points if i not in t)] for t in tri]
halves=[i for i,j in enumerate(opposite) if i<j]
incidences=[[i for i,t in enumerate(tri) if set(p)<=set(t)] for p in combinations(points,2)]
acts=[tuple(slot[tuple(sorted(perm[p] for p in t))] for t in tri) for perm in permutations(points)]
def orbit(w):
    return {tuple(w[i] for i in a) for a in acts}
def census():
    integer=set()
    for vals in product(range(3),repeat=10):
        v=[0]*20
        for i,x in zip(halves,vals):
            v[i]=x;v[opposite[i]]=2-x
        if all(sum(v[i] for i in row)==4 for row in incidences):integer.add(tuple(v))
    remaining=set(integer);classes={}
    while remaining:
        o=orbit(next(iter(remaining))); assert o<=integer
        key=min(o);classes[key]={'size':len(o),'doubled':key.count(2),'roots':[[],[]]}
        remaining-=o
    raw=(root/'rooted-input.des').read_bytes()
    assert sha256(raw).hexdigest()=='3c3878855f3715d60b2cc58bc3adf8585ac5015550c312f82fbfe93457541ea2'
    for i,part in enumerate(re.findall(r'blocks := (.*?)isBinary',raw.decode(),re.S)):
        lines=[tuple(map(int,t)) for t in re.findall(r'\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]',part)]
        assert Counter(p for t in lines for p in combinations(sorted(t),2))==Counter(combinations(range(1,14),2))
        for center in range(1,14):
            pairs=sorted(tuple(sorted(set(t)-{center})) for t in lines if center in t)
            rank={x:j for j,b in enumerate(pairs) for x in b}
            freq=Counter(tuple(sorted(rank[x] for x in l)) for l in lines if center not in l)
            w=tuple(freq[t] for t in tri);assert w in integer
            classes[min(orbit(w))]['roots'][i].append(center)
    return {'balanced_labelled_profiles':len(integer),'triples':tri,'classes':[
        dict(representative=k,**v) for k,v in sorted(classes.items())]}
if __name__=='__main__':
    result=census(); (root/'profiles.json').write_text(json.dumps(result,indent=2)+'\n')
    for row in result['classes']:print(row['size'],row['doubled'],list(map(len,row['roots'])))
