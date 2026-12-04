"""Search all real specializations of 18 odd signed-sum forms on four generators."""
import itertools
import math
import time
import sys
import numpy as np
from functools import lru_cache
from collections import Counter
from random import Random

def norm(a):
    a=tuple(int(x) for x in a)
    z=next((x for x in a if x),0)
    return tuple(x//(math.gcd(*a)*(1 if z>0 else -1)) for x in a) if z else a

ternary=list(itertools.product((-1,0,1),repeat=4))
unsigned=sorted({norm(v) for v in ternary if any(v)})
basis=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
forms=basis+[v for v in unsigned if sum(c!=0 for c in v)==3]
index={v:i for i,v in enumerate(forms)}
sig6=np.asarray([v for v in itertools.product((-1,0,1),repeat=6) if next((x for x in v if x),0)==1 and sum(abs(c) for c in v)%2==0],dtype=np.int64)
sig4=np.asarray(unsigned,dtype=np.int64)
def gapguards(vs):
    out=set(unsigned)
    for a,b in itertools.combinations(vs,2):
        out.add(norm(tuple(x-y for x,y in zip(a,b))))
        out.add(norm(tuple(x+y for x,y in zip(a,b))))
    return np.array(sorted(out),dtype=np.int64)
def orbitreps(hole_count=2):
    perms=[]
    for p in itertools.permutations(range(4)):
      for signs in itertools.product((1,-1),repeat=4):
        perms.append(tuple(index[norm(tuple(v[j]*sg for j,sg in zip(p,signs)))] for v in forms))
    rem=set(itertools.combinations(range(4,20),hole_count)); r=[]
    while rem:
      holes=min(rem); orbit={tuple(sorted(p[a] for a in holes)) for p in perms}
      rem-=orbit;r.append((holes,len(orbit)))
    return r

# A canonical primitive set of equations specifying the subspace. Compute the
# reduced row echelon form by fraction-free row elimination followed by gcds.
def insert(rows,h):
    row=tuple(h)
    for base in rows:
        j=next(i for i,t in enumerate(base) if t)
        if row[j]:
            row=norm(tuple(base[j]*x-row[j]*y for x,y in zip(row,base)))
    if not any(row):return rows
    j=next(i for i,t in enumerate(row) if t)
    new=[norm(tuple(row[j]*x-v[j]*y for x,y in zip(v,row))) if v[j] else v for v in rows]
    return tuple(sorted(new+[row],key=lambda v:next(i for i,t in enumerate(v) if t)))

def projection(rows):
    pivots=[next(i for i,t in enumerate(q) if t) for q in rows]
    free=[i for i in range(4) if i not in pivots]
    mat=[]
    for i in free:
        scalar=math.lcm(*(q[j] for q,j in zip(rows,pivots)))
        v=[0]*4;v[i]=scalar
        for q,j in zip(rows,pivots):v[j]=-q[i]*(scalar//q[j])
        g=math.gcd(*v);mat.append([z//g for z in v])
    return np.asarray(mat,dtype=np.int64).T

def run(holes,limit=0):
    vs=np.array([v for i,v in enumerate(forms) if i not in holes],dtype=np.int64)
    guards=gapguards(vs)
    seen=set();stats=Counter();start=time.monotonic();rng=Random(0)
    choices=list(itertools.combinations(range(len(vs)),6));rng.shuffle(choices)
    # Precompute relations on each of the random first sextuples. Candidate
    # tests on all sextuples are needed only on a possible unsolved leaf.
    @lru_cache(None)
    def rels(indices):
        return sig6 @ vs[list(indices),:]
    def visit(rows):
        if rows in seen:return True
        seen.add(rows);r=4-len(rows);stats['r'+str(r)]+=1
        if any(sum(row)%2 for row in rows):
            stats['parity_row']+=1;return True
        mat=projection(rows);guardimage=guards@mat
        if r==1 and any(int(x)%2==0 for x in mat[:,0]):
            stats['parity_line']+=1;return True
        if np.any(np.all(guardimage==0,axis=1)):
            stats['bad_guard']+=1;return True
        tested=0
        for idx in choices:
            rr=rels(idx); ss=rr@mat
            if np.any(np.all(ss==0,axis=1)):continue
            tested+=1
            if r==1:
                stats['certified_line']+=1;return True
            norms={norm(u) for u in rr}
            children={insert(rows,h) for h in norms}
            assert rows not in children
            stats['independent_selected']+=1
            if not all(visit(c) for c in sorted(children)):return False
            return True
        print('GENERIC COUNTERMODEL',holes,rows,mat.tolist(),flush=True);return False
    ok=visit(())
    print('HOLES',holes,'OK',ok,'stats',dict(stats),'nseconds',round(time.monotonic()-start,3),'maxparts',rels.cache_info(),flush=True)
    return ok,stats
if __name__=='__main__':
    hole_count=int(sys.argv[1]) if len(sys.argv)>1 else 2
    selected=int(sys.argv[2]) if len(sys.argv)>2 else None
    print('forms',forms,'orbits',orbitreps(hole_count),flush=True)
    for i,(holes,n) in enumerate(orbitreps(hole_count)):
        if selected is None or selected==i:run(holes)
