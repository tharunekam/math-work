"""Enumerate the feasible endpoint halves and find exact common interpolants by arc consistency."""
from functools import cache
from itertools import combinations
from pathlib import Path
import json
import numpy as np

P=Path(__file__).parent
data=json.loads((P/'polytope.json').read_text())
D=data['scale'];V=data['vertices'];N=len(V[0])
E=next(g['edges'] for g in data['graphs'] if g['key']==data['target'])
G=np.zeros((N,N),dtype=np.int64)
for i,j in E:G[i,j]=G[j,i]=1
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m-=b
def halves(v):
    pool=set()
    active=sum((a>0)<<i for i,a in enumerate(v)); mask=active
    while True:
        t=[a if mask>>i&1 else 0 for i,a in enumerate(v)]
        extra=D//2-sum(t)
        if extra>=0:
            if extra==0:
                if 25*sum(2*t[i]*t[j] for i,j in E)<=D*D:pool.add(tuple(t))
            else:
                for j in bits(active^mask):
                    if extra<=v[j]:
                        t[j]=extra
                        if 25*sum(2*t[i]*t[k] for i,k in E)<=D*D:pool.add(tuple(t))
                        t[j]=0
        if mask==0:break
        mask=(mask-1)&active
    return sorted(pool)
H=[np.array(halves(v),dtype=np.int64) for v in V]
assert min(len(q) for q in H)>0
@cache
def cost(i,j):return H[i]@G@H[j].T
@cache
def compat(i,j):
    rows=25*cost(i,j)<=D*D
    return tuple(int.from_bytes(np.packbits(r,bitorder='little').tobytes(),'little') for r in rows)
def one(ids,budget=500):
    steps=0
    def prop(dom):
        todo=list(ids)
        while todo:
            i=todo.pop()
            for j in ids:
                if i==j:continue
                keep=0
                arcs=compat(i,j)
                for a in bits(dom[i]):
                    keep |= arcs[a]
                    if keep&dom[j]==dom[j]:break
                now=keep&dom[j]
                if not now:return False
                if now!=dom[j]:dom[j]=now;todo.append(j)
        return True
    def solve(dom):
        nonlocal steps
        steps+=1
        if steps>budget or not prop(dom):return None
        cands=[i for i in ids if dom[i].bit_count()>1]
        if not cands:return [dom[i].bit_length()-1 for i in ids]
        i=min(cands,key=lambda j:dom[j].bit_count())
        key=lambda a:sum((compat(i,j)[a]&dom[j]).bit_count() for j in ids if j!=i)
        for a in sorted(bits(dom[i]),key=key,reverse=True):
            child=dict(dom);child[i]=1<<a
            leaf=solve(child)
            if leaf is not None:return leaf
            if steps>budget:return None
        return None
    return solve({i:(1<<len(H[i]))-1 for i in ids})
def run():
    cells=json.loads((P/'triangulation.json').read_text())['simplices']
    out={};missing=[]
    for j,cell in enumerate(cells):
        sol=one(cell)
        if sol is None:missing.append(j);continue
        assert all(25*int(cost(u,v)[sol[p],sol[q]])<=D*D for p,u in enumerate(cell) for q,v in enumerate(cell))
        out[j]=sol
    packet={'scale':D,'vertices':len(V),'cells':len(cells),'safeEndpointCounts':list(map(len,H)),
            'singlePolicies':out,'missing':missing}
    (P/'direct-interpolation.json').write_text(json.dumps(packet,separators=(',',':'))+'\n')
    print(len(out),len(missing),flush=True)
if __name__=='__main__':run()
