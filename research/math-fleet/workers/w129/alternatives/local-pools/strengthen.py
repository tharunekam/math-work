"""Replace every learned clause by the assumptions actually used in its RUP conflict.
Earlier strengthened clauses may yield earlier conflicts. Preserve only the final
empty clause's dependencies and validate the resulting trace separately.
"""
from pathlib import Path
from collections import defaultdict
import os, sys, gzip
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'cert'))
from geometric_cnf import instance

def strengthen(source, dest):
    _, geom = instance()
    base=len(geom)
    rows={j:tuple(c) for j,(_,c) in enumerate(geom,1)}
    tags={j:frozenset(r) for j,r in rows.items()}
    index=defaultdict(list);exact={}
    def register(j):
        if not rows[j]:return
        exact[tags[j]]=j
        key=min(rows[j],key=lambda lit:len(index[lit]))
        index[key].append(j)
    for j in rows:register(j)
    seen={};aliased={};last=None
    before=after=aliascount=0
    for line in (gzip.open(source,'rt') if str(source).endswith('.gz') else open(source)):
        words=line.split()
        if not words or words[0]=='c' or words[1]=='d':continue
        a=list(map(int,words));j=a[0];z=a.index(0,1);claim=a[1:z];old_hints=a[z+1:-1]
        # Encoded by a positive reason clause ID or a negative 1-based assumption index.
        causes={l: -i for i,l in enumerate(claim,1)}
        deps={}; ordered=[]; conflict=None
        for old in old_hints:
            h=aliased.get(old,old);c=rows[h]
            if any(-l in causes for l in c):continue
            free=[l for l in c if l not in causes]
            if len(free)>1: raise ValueError(('non-unit',j,h,free))
            deps[h]=[causes[l] for l in c if l in causes]; ordered.append(h)
            if not free:conflict=h;break
            causes[-free[0]]=h
        if conflict is None:raise ValueError(('no conflict',j))
        stack=[conflict];need=set();assumptions=set()
        while stack:
            h=stack.pop()
            if h<0:assumptions.add(-h);continue
            if h not in need:need.add(h);stack.extend(deps[h])
        reduced=tuple(l for i,l in enumerate(claim,1) if i in assumptions)
        before+=len(claim);after+=len(reduced)
        ns=frozenset(reduced)
        candidate=exact.get(ns)
        if candidate is None:
            for lit in reduced:
                for k in index[lit]:
                    if len(rows[k]) < len(reduced) and tags[k]<=ns:
                        candidate=k;break
                if candidate is not None:break
        if candidate is not None:
            aliased[j]=candidate;aliascount+=1
            if not reduced:raise ValueError('duplicate empty')
            continue
        rows[j]=reduced;tags[j]=ns;seen[j]=[h for h in ordered if h in need]
        register(j)
        if not reduced:last=j;break
    if last is None:raise ValueError('no empty')
    keep=set();stack=[last]
    while stack:
        k=stack.pop()
        if k>base and k not in keep:keep.add(k);stack.extend(seen[k])
    hints=sum(len(seen[k]) for k in keep)
    usedinputs={h for k in keep for h in seen[k] if h<=base}
    with open(dest,'w') as out:
        for k in sorted(keep):print(k,*rows[k],0,*seen[k],0,file=out)
    print('rows',len(keep),'hints',hints,'inputs',len(usedinputs),'literals_in_retained_rows',sum(len(rows[k]) for k in keep),'assumptions_before_after',before,after,'aliases',aliascount,flush=True)
if __name__=='__main__':strengthen(sys.argv[1],sys.argv[2])
