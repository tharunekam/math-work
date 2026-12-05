"""Translate the archived W128 adjacent-half duals to original 90-position windows."""
from collections import Counter
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import gzip
import json
import zipfile

ARCHIVE="research/math-fleet/workers/w128/adaptive/beyond48/family23.zip"
BANK={4:3,12:8,18:11,24:14,30:18,32:18,45:24}
def load(data):
    with zipfile.ZipFile(BytesIO(data)) as z:
        receipt=json.loads(z.read("family23-receipt.json"))
        for f,h in receipt["files"].items():assert sha256(z.read(f)).hexdigest()==h
        costs=[json.loads(l) for l in gzip.decompress(z.read("size23-costs.jsonl.gz")).splitlines()]
        refined=dict(json.loads(l) for l in gzip.decompress(z.read("size23-refined.jsonl.gz")).splitlines())
        masks=list(map(int,z.read("size23-masks.txt").split()))
    assert masks==[r['mask'] for r in costs] and len(set(masks))==2892
    rows=[(a,d,w,cap) for w,cap in BANK.items() for d in range(1,89//(w-1)+1) for a in range(90-(w-1)*d)]
    def lift(tree):
        op=tree[0]
        if op=='s':return ('s',45+tree[1],lift(tree[2]),lift(tree[3]))
        assert op in ['l','c']
        den,terms=(0,[[tree[1],1]]) if op=='c' else tree[1:]
        return ('l',den,[(*rows[j],weight) for j,weight in terms])
    cases={}
    for r in costs:
        m=r['mask'];assert m.bit_count()==23
        tree=lift(refined[m]) if m in refined else ('l',r['denominator'],[tuple(row) for row in r['rows']])
        cases[m]=tree
    return cases

def verify(tree,yes,no,stats,used):
    if tree[0]=='s':
        _,i,on,off=tree;assert i<90 and not (yes|no)>>i&1
        stats['splits']+=1
        verify(on,yes|(1<<i),no,stats,used)
        verify(off,yes,no|(1<<i),stats,used);return
    _,den,rows=tree
    assert den>=0
    coeff=[0]*90;cost=0
    for a,d,w,b,c in rows:
        assert BANK[w]==b and d>0 and a+(w-1)*d<90 and c>0
        cost+=b*c;used.add(w)
        for j in range(a,a+w*d,d):coeff[j]+=c
    slack=sum(max(0,den-x) for i,x in enumerate(coeff) if not no>>i&1)
    bonus=sum(max(0,x-den) for i,x in enumerate(coeff) if yes>>i&1)
    assert cost+slack < 41*den+bonus
    stats['leaves']+=1;stats['rows']+=len(rows)

def classify(cases):
    counts=Counter();groups=Counter();details={}
    for m,tree in cases.items():
        sub=Counter();caps=set();verify(tree,m,((1<<45)-1)^m,sub,caps)
        counts.update(sub);groups[tuple(sorted(caps))]+=1
        details[m]=(sub,caps)
    return {'checked_prefixes':len(cases),**counts,'cases_requiring_width45':sum(x for s,x in groups.items() if 45 in s),
            'row_width_groups':{','.join(map(str,g)):n for g,n in sorted(groups.items())}},details

if __name__=='__main__':
    import sys
    r,_=classify(load(Path(sys.argv[1]).read_bytes()))
    print(json.dumps(r,indent=2))
