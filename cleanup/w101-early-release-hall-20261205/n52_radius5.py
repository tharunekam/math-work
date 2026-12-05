"""Independent exact local-repair exclusion for W101's 198-square N52 seed.

Input: math-work aae9f75a77ae3318123842433413e204ed9d7cc9,
research/math-fleet/workers/w101/packing/n51-diagonal/N52-48-of-52-two-boards.json
Git blob 98afaa5458a72d60f960872e1546b5358f3cd1be.
Use secondBoard.tiles, NOT additionalNear (which contains overlaps).
Keep the 102-square and all labels in the original board assignment fixed.
Only remove/reposition up to five of the 28 placed rectangles on the 198-board,
and insert all four missing labels 10,13,19,35. This is not a global N52 exclusion.

Proof of completeness:
(1) Each gap component is four-connected. If it does not touch a removed
rectangle, its area must be a subset sum of the four missing rectangle areas.
None of the seven original gap areas is such a subset sum.
(2) Collapsing each gap and each placed rectangle to a vertex preserves
four-connected components of the empty cells after arbitrary deletions.
Each newly placed rectangle is connected, hence its area belongs to exactly
one such component. Check a disjoint allocation of the missing + removed
labels by area to all these components.
(3) Enumerate every possible integer-coordinate placement in both orientations
of each available tile using the occupied integral image. If any free cell
is not covered by any placement, or any tile has no placement, no tiling exists.
(4) In row-major order, the first free cell must be the top-left corner of
the rectangle covering it (all preceding cells are occupied). Recursing over
all unused labels and both orientations is therefore complete.

Observed replay, 2026-12-05:
Original gap areas: 149,1047,288,50,84,290,24 (sum 1932).
Deletion radius | all subsets | touch all gaps | exact area allocation
0 | 1 | 0 | 0
1 | 28 | 0 | 0
2 | 378 | 0 | 0
3 | 3276 | 2 | 0
4 | 20475 | 119 | 5
5 | 98280 | 2467 | 184
All five radius-four area survivors have an uncovered cell.
Of the 184 radius-five area survivors, 179 have an uncovered cell.
The five remaining deletion sets and exact DFS node counts:
(1,22,34,36,45): 74
(1,22,36,45,49): 74
(1,34,36,44,45): 3
(1,36,40,44,45): 3
(1,36,44,45,49): 3
All five are UNSAT by exhaustive DFS (157 nodes, zero memoization hits).
Thus at least six originally placed rectangles must move in any repair
of this fixed-assignment seed. Total 122438 subsets (radii 0..5).
A radius-six exploratory run timed out and is NOT an exclusion.
Ordinary finite proof + computational replay, NOT a Lean kernel receipt.
Run: python3 n52_radius5.py (NumPy, SciPy).
"""
import numpy as np
from scipy.ndimage import label
from itertools import combinations
from collections import Counter
from functools import lru_cache

T=[(1,41,18,1,2),(4,146,96,4,5),(7,74,95,8,7),(11,0,0,12,11),(12,0,11,13,12),(16,41,0,17,16),(22,19,0,22,23),(25,173,172,25,26),(26,146,172,27,26),(27,124,31,27,28),(28,45,39,29,28),(31,124,0,32,31),(34,40,67,34,35),(36,119,59,37,36),(37,160,41,38,37),(40,0,67,40,41),(41,156,0,42,41),(42,156,78,42,43),(43,0,108,44,43),(44,0,23,45,44),(45,74,49,45,46),(46,48,151,46,47),(47,0,151,48,47),(48,76,0,48,49),(49,44,102,50,49),(50,94,95,51,50),(51,146,121,52,51),(52,94,145,52,53)]
M=[10,13,19,35]
A=np.zeros((198,198),dtype=np.int16)
for n,x,y,w,h in T:
    assert sorted([w,h])==[n,n+1] and x+w<=198 and y+h<=198 and not A[y:y+h,x:x+w].any()
    A[y:y+h,x:x+w]=n
L,n=label(A==0)
areas=np.bincount(L.ravel())[1:]
print('gap areas',areas.tolist(),'total',sum(areas))
assert sum(areas)==sum(n*(n+1) for n in M)
assert not set(areas)&{sum(n*(n+1) for n in c) for k in range(5) for c in combinations(M,k)}
V=np.where(A>0,A,-L)
E={int(v):set() for v in np.unique(V)}
for a,b in [(V[:,:-1],V[:,1:]),(V[:-1,:],V[1:,:])]:
    for x,y in np.unique(np.stack([a.ravel(),b.ravel()],axis=1),axis=0):
        if x!=y:E[int(x)].add(int(y));E[int(y)].add(int(x))
W={n:n*(n+1) for n,*_ in T};W.update({-i:int(a) for i,a in enumerate(areas,1)})
gaps=set(range(-len(areas),0));labels=sorted(n for n,*_ in T)
assert all(W[v]==int((V==v).sum()) for v in E)
def groups(R):
    todo=gaps|set(R);out=[]
    while todo:
        s={todo.pop()};front=list(s)
        for v in front:
            news=E[v]&todo;todo-=news;s|=news;front+=list(news)
        out.append(s)
    return out
def alloc(R,gs):
    ts=M+list(R);aa=[n*(n+1) for n in ts];sums=[0]*(1<<len(aa))
    for m in range(1,len(sums)):
        b=m&-m;sums[m]=sums[m^b]+aa[b.bit_length()-1]
    sizes=sorted([sum(W[v] for v in g) for g in gs]);choices={z:[m for m,s in enumerate(sums) if s==z] for z in sizes}
    def dfs(i,used):
        if i==len(sizes):return used==len(sums)-1
        return any(not (m&used) and dfs(i+1,used|m) for m in choices[sizes[i]])
    return dfs(0,0)
def placement_screen(R):
    vacant=np.isin(A,[0,*R]);occupied=~vacant
    P=np.pad(occupied.astype(np.int32),((1,0),(1,0))).cumsum(0).cumsum(1)
    U=np.zeros((199,199),np.int32);counts={}
    for n in M+list(R):
        counts[n]=0
        for w,h in [(n,n+1),(n+1,n)]:
            Y,X=np.where(P[h:,w:]-P[:-h,w:]-P[h:,:-w]+P[:-h,:-w]==0)
            counts[n]+=len(Y)
            np.add.at(U,(Y,X),1);np.add.at(U,(Y+h,X),-1);np.add.at(U,(Y,X+w),-1);np.add.at(U,(Y+h,X+w),1)
        if counts[n]==0:return ('no-fit',n)
    C=U.cumsum(0).cumsum(1)[:198,:198];uncovered=vacant&(C==0)
    if uncovered.any():
        y,x=np.argwhere(uncovered)[0];return ('uncovered',(int(x),int(y)))
    return ('survive',counts)
def solve(R):
    vacant=np.isin(A,[0,*R]);rs=tuple(sum(1<<int(x) for x in np.flatnonzero(row)) for row in vacant)
    ids=tuple(sorted(M+list(R),reverse=True));nodes=0
    @lru_cache(maxsize=200000)
    def dfs(rs,mask):
        nonlocal nodes
        nodes+=1
        if not mask:return () if not any(rs) else None
        y=next((i for i,r in enumerate(rs) if r),None)
        if y is None:return None
        x=(rs[y]&-rs[y]).bit_length()-1
        for i,n in enumerate(ids):
            if not (mask>>i&1):continue
            for w,h in [(n,n+1),(n+1,n)]:
                if x+w>198 or y+h>198:continue
                b=((1<<w)-1)<<x
                if not all(rs[j]&b==b for j in range(y,y+h)):continue
                z=rs[:y]+tuple(rs[j]^b for j in range(y,y+h))+rs[y+h:]
                s=dfs(z,mask^(1<<i))
                if s is not None:return ((n,x,y,w,h),)+s
        return None
    s=dfs(rs,(1<<len(ids))-1);return s,nodes,dfs.cache_info().hits
expected=[(1,0,0,0),(28,0,0,0),(378,0,0,0),(3276,2,0,0),(20475,119,5,0),(98280,2467,184,5)]
for k in range(6):
    c=Counter()
    for R in combinations(labels,k):
        c['all']+=1
        if any(not(E[g]&set(R)) for g in gaps):continue
        c['hit']+=1
        if not alloc(R,groups(R)):continue
        c['area']+=1
        test=placement_screen(R)
        c[test[0]]+=1
        if test[0]!='survive':continue
        s,n,h=solve(R)
        print('exact',R,s,'nodes',n,'cache hits',h)
        assert s is None
    print('radius',k,dict(c))
    assert tuple(c[x] for x in ['all','hit','area','survive'])==expected[k]
