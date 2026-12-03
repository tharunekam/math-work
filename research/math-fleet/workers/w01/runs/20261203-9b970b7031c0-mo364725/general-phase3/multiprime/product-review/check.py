"""Independent chart and partition check for the 6,10,15 example."""
from collections import defaultdict, deque
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

here=Path(__file__).resolve().parent
phase=next(p for p in here.parents if p.name=='general-phase3')
src=phase/'multiprime/checkpoint-b5eb92a09aca'
digest=lambda p:sha256(p.read_bytes()).hexdigest()
manifest=json.loads((src/'manifest.json').read_text())
assert all(digest(src/k)==v for k,v in manifest['hashes'].items())
original=json.loads((src/'product-6-10-15.json').read_text())
with TemporaryDirectory() as tmp:
    replay=subprocess.run([sys.executable,str(src/'replay_product.py')],cwd=tmp,capture_output=True,check=True)
assert replay.stdout==(src/'product-6-10-15.json').read_bytes() and not replay.stderr

def factor(d,last):
    level=3*d;apex=3+level;allfaces=[];active=[];caps=set()
    for i in range(level):
        n=(i+1)%level
        x,y=i+3,n+3
        a,b=i%3,n%3
        faces=[(x,y,b),(x,b,a),(apex,y,x)]
        allfaces.extend(faces)
        active.extend(faces[:2] if last else faces)
        caps.add(tuple(sorted((x,y))))
    assert len(set(tuple(sorted(f)) for f in allfaces))==3*level
    incidences=defaultdict(list)
    for j,s in enumerate(active):
        for i in range(3):
            e=s[:i]+s[i+1:]
            incidences[tuple(sorted(e))].append((j,(-1)**(i+int(e[0]>e[1]))))
    branch=incidences[0,1]
    assert len(branch)==d and len(set(v for _,v in branch))==1
    graph=[set() for _ in active]
    for e,inc in incidences.items():
        if e[1]<3 or (last and e in caps):continue
        assert len(inc)==2
        (l,a),(r,b)=inc
        assert a==-b
        graph[l].add(r);graph[r].add(l)
    marks={v for v,_ in branch}
    root=max(set(range(len(active)))-marks)
    return graph,marks,root,len(allfaces),len(caps) if last else 0

U=np.array([[3,1,2],[5,2,3],[7,2,6]])
# Explicit Laplace determinant.
a,b,c=U
det=int(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))
assert det==1
degrees=U.sum(1).tolist()
factors=[factor(d,i==2) for i,d in enumerate(degrees)]

def different_growth(g,marks,root,quota):
    # Independently choose the highest-index nearest unvisited mark, then
    # retract the rest of the factor onto its connected marked region.
    born={root:0}
    for part,n in enumerate(quota,1):
        for _ in range(n):
            frontier=set(born);parent={v:None for v in born}
            while not (frontier & (marks-set(born))):
                nxt=set()
                for v in sorted(frontier,reverse=True):
                    for w in sorted(g[v],reverse=True):
                        if w not in parent:parent[w]=v;nxt.add(w)
                assert nxt
                frontier=nxt
            v=max(frontier & (marks-set(born)))
            while v not in born:
                born[v]=part;v=parent[v]
    assert marks<=born.keys()
    q=deque(sorted(born,reverse=True))
    while q:
        v=q.popleft()
        for w in sorted(g[v],reverse=True):
            if w not in born:born[w]=born[v];q.append(w)
    assert len(born)==len(g)
    return np.array([born[i] for i in range(len(g))])

times=[different_growth(g,P,x,U[i]) for i,(g,P,x,_,_) in enumerate(factors)]
shape=tuple(map(len,times))
color=np.maximum(1,np.maximum(np.maximum(times[0][:,None,None],times[1][None,:,None]),times[2][None,None,:]))
ids=np.arange(color.size).reshape(shape)
flat=color.reshape(-1)
edges1=[];edges2=[]
for i,(g,P,x,_,_) in enumerate(factors):
    for a,ng in enumerate(g):
        for b in ng:
            if b<a:continue
            left=np.take(ids,a,axis=i).ravel();right=np.take(ids,b,axis=i).ravel()
            same=flat[left]==flat[right]
            edges1.append(left[same]);edges2.append(right[same])
l=np.concatenate(edges1);r=np.concatenate(edges2)
graph=coo_matrix((np.ones(len(l),dtype=np.uint8),(l,r)),shape=(color.size,color.size)).tocsr()
n,labs=connected_components(graph,directed=False);assert n==3
assert all(len(set(labs[flat==j]))==1 for j in (1,2,3))
res=np.zeros((3,3),dtype=int);base=[x for _,P,x,_,_ in factors]
for i,(g,P,x,_,_) in enumerate(factors):
    for t in P:
        site=base.copy();site[i]=t
        res[i,color[tuple(site)]-1]+=1
assert np.array_equal(res,U)
fcount=np.prod([v for _,_,_,v,_ in factors]).item()
cap=fcount-color.size
assert (fcount,cap,color.size)==(656100,218700,437400)
print(json.dumps({'original_frozen_replay_exact_byte_match':True,'independent_method':'Oriented actual cylinder and cap triangles, independent high-index rooted growth, retraction of unused vertices per factor, full sparse Cartesian adjacency components via scipy, exact 3-by-3 Laplace determinant','factor_active_complex_sizes':shape,'ordinary_coherent_factor_edges':[sum(map(len,g))//2 for g,_,_,_,_ in factors],'independent_shell_sizes':np.bincount(flat)[1:].tolist(),'connected_components':n,'common_sign_branch_counts':res.tolist(),'active_join_facets':color.size,'old_facets':fcount,'cap_pivots':cap,'forest_edges_needed':color.size-n,'residual_determinant':det},indent=2))
