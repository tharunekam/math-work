"""Check the exact natural-number predicates encoded in FiniteGridLicense."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
own=Path(__file__).resolve().parent.parent
p=own.parent/'uniform/group-refs-witness.jsonl'
rows=list(map(json.loads,p.read_text().splitlines()))
groups=defaultdict(list)
calls=0
def cutsub(x,y):return max(0,x-y)
def slice_ok(n,s,g,a,h,r):
    global calls
    assert len(r)==h and all(x>0 for x in r)
    for j in range(h-1):
        i=a+j
        if cutsub(g,i)<=cutsub(n,s):
            lf=r[j+1]*((i+1)*(cutsub(cutsub(n,s),cutsub(g,i))+1))
            rf=r[j]*(cutsub(s,i)*cutsub(g,i))
            assert lf<=rf,(n,s,g,a,h,i,lf,rf)
            calls+=1
for i,r in enumerate(rows):
    g=r['g'];a,c=r['lower'];A,C=r['upper'];U,V=r['caps']
    assert A+1-a>0 and C+1-c>0 and A<=g and C<=g
    for k,L,H in r['intervals']:
        b=2*k-2
        assert k<=L<=H and b<=L and a<=cutsub(g,k) and c<=cutsub(g,cutsub(H,b))
        assert min(g,H-k)<=A or U<=A
        assert min(g,b)<=C or V<=C
        if r['method']=='degree':
            slice_ok(L,L-k,g,a,A+1-a,r['us'])
            slice_ok(H,b,g,c,C+1-c,r['vs'])
        groups[g,k].append((L,H,i))
nint=ntrips=0
for g in range(2,40):
    for k in range(115):
        low=max(5,cutsub(2*k,1),min(40,g+2))
        high=min(228,(34*k+2)//3)
        for L,H,_ in sorted(groups[g,k]):
            assert L==low
            low=H+1
            nint+=1
            ntrips+=H-L+1
        assert high<low
receipt={'scope':'independent cross-check of typed interval representation',
         'records':len(rows),'intervals':nint,'triples':ntrips,'nonzero_ratio_edge_checks':calls,
         'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'witness_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
         'segments_lean_sha256':hashlib.sha256((own/'FiniteGridSegments.lean').read_bytes()).hexdigest()}
Path(__file__).with_name('interval-crosscheck.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt)
