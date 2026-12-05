"""Check a triple witness table without canonization or obstruction search."""
import argparse
import hashlib
import json
import lzma
from collections import Counter
from itertools import combinations,groupby,product
from pathlib import Path
from check_witnesses import read_models

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('pairs',type=Path)
parser.add_argument('witnesses',type=Path)
parser.add_argument('retained',type=Path)
a=parser.parse_args()
base=Path(__file__).resolve().parent
models=read_models(base/'models.tsv')
obstructions={r['id'] for r in json.loads((base/'reduced-obstructions-256.json').read_text())}
positives={}
for line in a.retained.read_text().splitlines():
    p,x,u,v,w=map(int,line.split())
    positives[p,x,u%4096,v%4096,u>>12,v>>12&3,v>>14]=w
hit_positive=set();totals=Counter()
def records_by_root(lines):
    for p,grp in groupby(lines,key=lambda l:int(l.split()[0])):
        lookup={}
        for line in grp:
            r,*rest=map(int,line.split());*key,w=rest;key=tuple(key)
            if key in lookup:raise ValueError('duplicate triangle outcome')
            lookup[key]=w
        yield p,lookup
with lzma.open(a.witnesses,'rt') as cert,a.pairs.open() as pairs:
    groups=iter(records_by_root(cert));current=next(groups,None)
    for p,grp in groupby(pairs,key=lambda l:int(l.split()[1])):
        given={}
        if current is not None and current[0]==p:_,given=current;current=next(groups,None)
        allowed={}
        for line in grp:
            variant,_,*args=line.split()
            if variant=='P':
                x,y,col=map(int,args);allowed.setdefault(x,{}).setdefault(y,set()).add(col)
        for x,ns in allowed.items():
            for y,xy in ns.items():
                ys=allowed[y]
                for z in ns.keys() & ys.keys():
                    for c,d,e in product(xy,ns[z],ys[z]):
                        key=(x,y,z,c,d,e)
                        if key not in given:raise ValueError('uncovered compatible triangle')
                        w=given.pop(key);idx=w&65535;n,k,edges,_=models[idx]
                        expected=positives.get((p,*key))
                        if expected is not None and w!=expected:raise ValueError('unexpected retained witness')
                        if k=='K':
                            if n!=9 or expected is None:raise ValueError('invalid retained model')
                            hit_positive.add((p,*key))
                        elif idx not in obstructions:raise ValueError('invalid negative model')
                        sites=[w>>(16+4*i)&15 for i in range(n)];cols=[w>>(52+2*i)&3 for i in range(4)]
                        if sorted(cols)!=list(range(4)) or len(set(sites))!=n or max(sites)>8:raise ValueError('invalid injections')
                        if k=='F' and set((6,7,8))-set(sites):raise ValueError('forbidden proof misses a new vertex')
                        old=models[p][3];rows=[x,y,z];cross={(6,7):c,(6,8):d,(7,8):e}
                        for (i,j),shade in edges:
                            lo,hi=sorted((sites[i],sites[j]))
                            observed=old[lo][hi] if hi<6 else (rows[hi-6]>>(2*lo)&3 if lo<6 else cross[lo,hi])
                            if observed!=cols[shade]:raise ValueError('wrong witness edge')
                        totals[(k,n)]+=1
        if given:raise ValueError('extraneous terminal outcome')
    if current is not None:raise ValueError('extraneous root')
if hit_positive!=set(positives):raise ValueError('lost retained witnesses')
print('all compatible triangles directly validated:',sum(totals.values()),dict(totals))
print('sha256',hashlib.sha256(a.witnesses.read_bytes()).hexdigest())
