"""Identify the nine geometric Kummer classes as a finite permutation module."""
from pathlib import Path
from itertools import combinations, permutations
from functools import reduce
from operator import xor
import json
base=Path(__file__).resolve().parent
src=(base/'geometric_halves.py').read_text()
exec(src[:src.index("ep=[reduce")])
partitions=sorted(set(tuple(sorted((tuple(s),tuple(sorted(set(range(6))-set(s)))))) for s in combinations(range(6),3)))
perms=list(permutations(range(6)))
mark=marks[0];stab=[p for p in perms if mi(p,mark)==mark]
rps=[next(p for p in perms if mi(p,mark)==m) for m in marks]
def orbitals(target,im):
    avail=set(target);maps=[]
    while avail:
        s=min(avail);o={im(g,s) for g in stab};avail-=o
        maps.append([sum(1<<target.index(im(g,t)) for t in o) for g in rps])
    return maps
def partition(p,t):return tuple(sorted(tuple(sorted(p[i] for i in v)) for v in t))
def test(name,target,im):
    ops=orbitals(target,im)
    for mask in range(1,1<<len(ops)):
        t=[reduce(xor,(ops[k][j] for k in range(len(ops)) if mask>>k&1),0) for j in range(45)]
        if rank(t)==9 and rank([z|(w<<len(target)) for z,w in zip(t,chi)])==9:
            print('ISOMORPHISM',name,len(ops),mask,t[0]);return dict(name=name,orbitals=len(ops),choice=mask,base_column=t[0],columns=t)
    print('no',name,'in',len(ops),'orbits')
def pair(g,s):return tuple(sorted(g[i] for i in s))
def match(g,t):return tuple(sorted(pair(g,q) for q in t))
out=[]
for n,t,im in [('bipartitions',partitions,partition),('pairs',pairs,pair),('matchings',sorted(set(m[1]+(m[0],) for m in [])),match)]:
    if n=='matchings':t=sorted(set(tuple(sorted(m[1]+(m[0],))) for m in marks))
    z=test(n,t,im)
    if z:out.append(z)
(base/'nine_module.json').write_text(json.dumps(out,indent=2)+'\n')
