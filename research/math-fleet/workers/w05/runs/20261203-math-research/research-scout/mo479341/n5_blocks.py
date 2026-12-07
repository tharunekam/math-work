"""Compute disjoint rational dihedral blocks of Stanley's refined meander matrix."""
from functools import cache
from itertools import product
import sympy as sp

@cache
def arcs(left, right):
    if left==right:
        return ((),)
    return tuple(((left,j),)+a+b for j in range(left+1,right,2)
                 for a in arcs(left+1,j) for b in arcs(j+1,right))

def perm(pairs):
    d=dict(pairs);d.update((b,a) for a,b in pairs)
    return tuple(d[i] for i in range(len(d)))

def cycle_half(u,v):
    seen=set(); counts=[]
    for start in range(len(u)):
        if start in seen:continue
        j=start;n=0
        while j not in seen:
            seen.add(j);n+=1;j=u[v[j]]
        counts.append(n)
    out=tuple(sorted(counts)[::2]);assert sorted(out*2)==sorted(counts)
    return out

def transform_matching(u, relabel):
    transformed=[0]*len(u)
    for i,j in enumerate(u):transformed[relabel(i)]=relabel(j)
    return tuple(transformed)

def build(n=5):
    diagrams=tuple(map(perm,arcs(0,2*n))); index={u:i for i,u in enumerate(diagrams)}
    N=len(index)
    def op(f):
        A=sp.zeros(N)
        for j,u in enumerate(diagrams):A[index[transform_matching(u,f)],j]=1
        return A
    rot=op(lambda i:(i+1)%(2*n));ref=op(lambda i:(-i)%(2*n))
    partitions={}
    for i,u in enumerate(diagrams):
        for j,v in enumerate(diagrams):
            part=cycle_half(u,v)
            if part not in partitions:partitions[part]=sp.zeros(N)
            partitions[part][i,j]=1
    cent=rot**n
    cyc=sum((rot**(2*i) for i in range(n)),sp.zeros(N)); eye=sp.eye(N)
    for T in partitions.values():assert T*rot==rot*T and T*ref==ref*T
    blocks={}
    for c,s,trivial in product([1,-1],[1,-1],[True,False]):
        Q=(eye+c*cent)*(eye+s*ref)*(cyc if trivial else n*eye-cyc)
        cols=Q.columnspace()
        if not cols:continue
        B=sp.Matrix.hstack(*cols);idx=B.T.rref()[1];B0=B[list(idx),:];I=B0.inv()
        small={}
        for part,A in partitions.items():
            AB=A*B;small[part]=I*AB[list(idx),:]
            assert AB==B*small[part]
        blocks[c,s,trivial]=small
    assert sum(next(iter(A.values())).rows for A in blocks.values())==N
    return blocks

def show():
    for k,part in build().items():
        N=next(iter(part.values())).rows
        print(k,N,'p5 rank',part[(5,)].rank(),flush=True)
if __name__=='__main__':show()
