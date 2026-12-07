"""Find literal hypergraph isomorphisms transferring earlier 32-mark geometric obstructions."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
import argparse

def incidence(blocks):
    adj=[set() for _ in range(104)]
    for i,b in enumerate(blocks,32):
        for x in b:adj[x].add(i);adj[i].add(x)
    return adj

def iso(A,B):
    ga,gb=incidence(A),incidence(B)
    def visit(ca,cb):
        while True:
            pool={};ka=[];kb=[]
            for chart,g,into in [(ca,ga,ka),(cb,gb,kb)]:
                for v in range(104):
                    sig=(chart[v],tuple(sorted(chart[j] for j in g[v])))
                    into.append(pool.setdefault(sig,len(pool)))
            a,b=Counter(ka),Counter(kb)
            if a!=b:return
            prior=len(set(ca));ca,cb=ka,kb
            if len(a)==prior:break
        groups=[(n,k) for k,n in a.items() if n>1]
        if not groups:
            inv={v:i for i,v in enumerate(cb)};mapping=[inv[c] for c in ca[:32]]
            assert {tuple(sorted(mapping[x] for x in q)) for q in A}=={tuple(sorted(v)) for v in B}
            return mapping
        n,k=min(groups);x=ca.index(k)
        for y,ky in enumerate(cb):
            if ky!=k:continue
            ca2=ca[:];cb2=cb[:];ca2[x]=cb2[y]=len(a)
            ans=visit(ca2,cb2)
            if ans:return ans
    return visit([2]+[0]*31+[1]*72,[2]+[0]*31+[1]*72)

def block_shape(base,kind):
    return sorted({tuple(sorted((t^x if kind=='xor' else (x+t)%32) for x in q)) for t in range(32) for q in base})

def invariant(bs):
    sets=list(map(frozenset,bs));pairs={p for b in bs for p in combinations(b,2)}
    remaining=[{v for v in range(32) if v!=i and tuple(sorted((i,v))) not in pairs} for i in range(32)]
    # Distances in the uncovered-pair graph give an inexpensive relabelling invariant.
    dist=[]
    for i in range(32):
        visited=set();front={i};counts=[]
        while front:
            counts.append(len(front));visited|=front;front={y for v in front for y in remaining[v]}-visited
        dist.append(tuple(counts))
    return tuple(sorted(dist))
def main():
    p=argparse.ArgumentParser();p.add_argument('mixed',type=Path);p.add_argument('cyclic',type=Path);p.add_argument('binary',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    mixed=json.loads(a.mixed.read_bytes());cyc=json.loads(a.cyclic.read_bytes());bins=json.loads(a.binary.read_bytes())
    candidates=[]
    for r in cyc['classes']:candidates.append(('cyclic',r['id'],block_shape(r['full_bases']+[cyc['forced_short_orbit_base']],'cyclic')))
    for r in bins['GL_classes']:candidates.append(('binary',r['id'],block_shape([[0,*l] for l in r['binary_lines']],'xor')))
    results=[]
    for x in mixed if isinstance(mixed,list) else mixed['representatives']:
        key=x['group'];i=x['id'];B=x['blocks'];sig=invariant(B);match=None
        for scope,j,A in candidates:
            if sig!=invariant(A):continue
            g=iso(B,A)
            if g is not None:
                match={'target_group':scope,'target_id':j,'point_map':g};break
        results.append({'group':key,'id':i,'equivalent':match});print(key,i,'mapped' if match else 'new',flush=True)
        if not match:candidates.append((key,i,B))
        a.out.write_text(json.dumps(results,separators=(',',':'))+'\n')
if __name__=='__main__':main()
