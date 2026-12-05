"""Independent relational join and equation check for four transversal rows."""
from itertools import combinations,permutations,product
from functools import lru_cache
from pathlib import Path
import json
import numpy as np

def mk(S):return sum(1<<int(x) for x in set(S))
def rot(m,t):return ((m<<t)|(m>>(11-t)))&2047
def vals(m):return [x for x in range(11) if (m>>x)&1]
@lru_cache(None)
def difference(a,b):return mk((x-y)%11 for x in vals(a) for y in vals(b))
def d(a,b):return min((a-b)%11,(b-a)%11)
def shapes(col):
    triples=sorted({min(tuple(sorted((x-y)%11 for x in tri)) for y in tri) for tri in combinations(range(11),3)
                  if len({d(x,y) for x,y in combinations(tri,2)})==3})
    rs=[]
    for tri in triples:
        left=set(range(1,6))-{d(x,y) for x,y in combinations(tri,2)}
        for perm in permutations(sorted(left)):
            spacing=iter(perm)
            rs.append(tuple([0 if n==0 else 1 if n==1 else mk([0,next(spacing)]) if n==2 else mk(tri) for n in col]))
    return rs
@lru_cache(None)
def targets(patterns):
    # Anchor the first translation at zero and restore all common shifts.
    possible={patterns[0]}
    for pat in patterns[1:]:
        shifts={rot(pat,t) for t in range(11)}
        possible={u|v for u in possible for v in shifts if not (u&v)}
    return tuple(sorted({v for u in possible for t in range(11) if not ((v:=rot(u,t))&1)}))
@lru_cache(None)
def compatible_offsets(patterns,goal):
    choices=[[t for t in range(11) if rot(m,t)&goal==rot(m,t)] for m in patterns]
    return [c for c in product(*choices) if sum(rot(m,t) for m,t in zip(patterns,c))==goal
            and mk(x for m,t in zip(patterns,c) for x in vals(rot(m,t)))==goal]
def consistent(edges):
    potentials=[{} for _ in range(9)]
    graph=[{} for _ in range(9)]
    for row,a,b,offset in edges:
        graph[row].setdefault(a,[]).append((b,offset))
        graph[row].setdefault(b,[]).append((a,-offset))
    for row in range(9):
        pos=potentials[row]
        for x in graph[row]:
            if x in pos:continue
            todo=[x];pos[x]=0
            while todo:
                x=todo.pop()
                for y,offset in graph[row][x]:
                    v=(pos[x]+offset)%11
                    if y in pos:
                        if pos[y]!=v:return False
                    else:pos[y]=v;todo.append(y)
    return True
def main():
    cases=[json.loads(x)['columns'] for x in Path('../cyclic11/quotient4.jsonl').read_text().splitlines()]
    T=sorted({min(tuple(sorted((a*x+b)%11 for x in t)) for a in range(1,11) for b in range(11)) for t in combinations(range(11),4)})
    columns=np.array([(0,0,0,0)]+[(0,)+p for p in permutations(range(1,11),3)],dtype=np.int16)
    colid={tuple(map(int,v)):i for i,v in enumerate(columns)}
    raw=(columns[None,:,:]-columns[:,None,:])%11
    observed=np.bitwise_or.reduce(np.left_shift(1,raw),axis=2)
    size=np.array([i.bit_count() for i in range(2048)])
    delta=np.where(size[observed]==4,2047^observed,0)
    for ci,case in enumerate(cases):
        inc=[shapes(col) for col in case]
        matrices={};shared={}
        for i,j in combinations(range(6),2):
            rr=[r for r in range(9) if case[i][r]*case[j][r]]
            shared[i,j]=rr
            allowed=np.zeros((2048,20,20),dtype=bool)
            for x,y in product(range(20),repeat=2):
                pats=tuple(difference(inc[j][y][r],inc[i][x][r]) for r in rr)
                if sum(m.bit_count() for m in pats)!=7:continue
                gs=targets(pats)
                if gs:allowed[list(gs),x,y]=True
            matrices[i,j]=allowed
        first=min(matrices,key=lambda q:np.count_nonzero(matrices[q]))
        left,right=first
        for ti,t in enumerate(T):
            fixed=colid[t];cliques=0;valid=0
            allv=np.arange(20*len(columns),dtype=np.int16)
            dom={k:allv for k in range(6)}
            dom[left]=np.arange(20,dtype=np.int16);dom[right]=20*fixed+np.arange(20,dtype=np.int16)
            def verify(chosen):
                nonlocal valid
                layers=[]
                for i,j in combinations(range(6),2):
                    a,x=divmod(chosen[i],20);b,y=divmod(chosen[j],20)
                    rr=shared[i,j];pats=tuple(difference(inc[j][y][r],inc[i][x][r]) for r in rr)
                    options=compatible_offsets(pats,int(delta[a,b]))
                    layers.append([[(r,i,j,o) for r,o in zip(rr,allowed)] for allowed in options])
                layers.sort(key=len)
                def dfs(k,edges):
                    nonlocal valid
                    if k==len(layers):valid+=1;return
                    for option in layers[k]:
                        candidate=edges+option
                        if consistent(candidate):dfs(k+1,candidate)
                dfs(0,[])
            def join(ds,chosen):
                nonlocal cliques
                if not ds:cliques+=1;verify(chosen);return
                i=min(ds,key=lambda k:len(ds[k]))
                for u in ds[i]:
                    vi,s=divmod(int(u),20)
                    rest={}
                    for j,choices in ds.items():
                        if i==j:continue
                        v=choices//20;cols=choices%20
                        if i<j:keep=matrices[i,j][delta[vi,v],s,cols]
                        else:keep=matrices[j,i][delta[v,vi],cols,s]
                        if not np.any(keep):break
                        rest[j]=choices[keep]
                    else:join(rest,{**chosen,i:int(u)})
            join(dom,{})
            print(json.dumps(dict(quotient=ci,transversal_type=ti,first_edge=first,
                                  shape_cliques=cliques,verified_offset_assignments=valid)),flush=True)
if __name__=='__main__':main()
