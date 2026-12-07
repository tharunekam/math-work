"""Exact replay for the one-active six-landmark shell on 1/4 <= s <= 2/5.

All quantities use homogeneous integral input or fractions. No numerical
optimizer, external package, compiled proof object or network is required.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c):
    return dot(a,cross(b,c))
def volume6(t):
    return abs(det(*(sub(p,t[0]) for p in t[1:])))
def exact_point(v):
    assert len(v)==4 and v[0]>0 and all(type(x)==int for x in v)
    return tuple(F(x,v[0]) for x in v[1:])
def affine(row,p):
    return row[0]+dot(row[1:],p)

def check_domain(C):
    H=[[1,-1,0,0],[1,0,-1,0],[0,1,0,0],[0,0,0,1],[0,0,1,-1],[-3,2,2,2],
       [12,-5,-5,-5],[-2,2,1,1],[2,-1,-1,0],[2,-1,0,-1],[2,0,-1,-1]]
    assert C['inequalities']==H
    vertices=[exact_point(v) for v in C['vertices']]
    enumerated=set()
    for x in combinations(H,3):
        A=[r[1:] for r in x]; D=det(*A)
        if D==0: continue
        p=tuple(F(det(*[tuple(-r[0] if j==k else r[j+1] for j in range(3)) for r in x]),D) for k in range(3))
        if all(affine(r,p)>=0 for r in H): enumerated.add(p)
    assert len(enumerated)==len(vertices)==9 and set(vertices)==enumerated
    facets=set(frozenset(i for i,p in enumerate(vertices) if affine(r,p)==0) for r in H)
    facets={f for f in facets if len(f)>=3}
    assert facets==set(map(frozenset,C['facets'])) and len(facets)==len(C['facets'])
    center=tuple(sum(p[j] for p in vertices)/len(vertices) for j in range(3))
    assert all(affine(r,center)>0 for r in H)
    full_volume=0
    for order in C['facets']:
        V=[vertices[i] for i in order]; n=len(V)
        normal=cross(sub(V[1],V[0]),sub(V[2],V[0]))
        assert dot(normal,normal)>0 and len(set(order))==n
        for j in range(n):
            a,b=V[j],V[(j+1)%n]
            assert all(dot(normal,cross(sub(b,a),sub(V[k],a)))>0 for k in range(n) if k!=j and k!=(j+1)%n)
        for j in range(1,n-1): full_volume+=volume6([center,V[0],V[j],V[j+1]])
    roots=[[vertices[i] for i in g['root']] for g in C['roots']]
    assert len(roots)==7 and all(volume6(t)>0 for t in roots)
    assert sum(map(volume6,roots))==full_volume
    # The separating axes below exhaust tetrahedral face normals and edge pairs.
    # This checker only accepts a pair when it exhibits an actual separating plane.
    for a,b in combinations(roots,2):
        faces=[cross(sub(t[j],t[i]),sub(t[k],t[i])) for t in (a,b) for i,j,k in combinations(range(4),3)]
        edges=lambda t:[sub(t[i],t[j]) for i,j in combinations(range(4),2)]
        axes=faces+[cross(u,v) for u,v in product(edges(a),edges(b))]
        assert any(any(w) and (max(dot(p,w) for p in a)<=min(dot(p,w) for p in b)
            or max(dot(p,w) for p in b)<=min(dot(p,w) for p in a)) for w in axes)
    return roots,full_volume

def capacities(p):
    t,u,v=p; h=2-t-u-v
    w=[t,u,v,t,u,v,t+h,u+h,v+h]
    assert min(w)>=0 and sum(w)==6
    return w
def selector(w,idx):
    assert type(idx)==int and 0<=idx<9*512
    mask,j=divmod(idx,9);assert not (mask>>j&1)
    order=[i for i in range(9) if mask>>i&1]+[j]+[i for i in range(9) if i!=j and not (mask>>i&1)]
    assert sorted(order)==list(range(9))
    rem=F(3); s=[F(0)]*9
    for k in order: s[k]=min(rem,w[k]);rem-=s[k]
    assert sum(s)==3 and all(0<=x<=y for x,y in zip(s,w))
    return s
def models(s,t):
    def pair(i,j):
        return (s[i]*t[j]+s[j]*t[i])/2
    common=sum(pair(i,j+3) for i in range(3) for j in range(3) if i!=j)
    common+=sum(pair(i,7) for i in [1,4])+sum(pair(i,8) for i in [2,5])
    horiz=[pair(6,7),pair(6,8),pair(7,8)]
    vertical=pair(0,6)+pair(3,6); diag=pair(0,3)
    return [common+sum(horiz)-h+v for v in [vertical,diag+vertical/2] for h in horiz]

def replay(C):
    assert [C['units'],C['half'],C['mixture_denominator']]==[6,3,100000000]
    limits={'six-landmark-one-active-v1':(F(18,25),168),'six-landmark-one-active-uniform-gap-v1':(F(3591,5000),264)}
    limit,terminals=limits[C['schema']]
    roots,vol=check_domain(C);counts=Counter();peak={};definitions=0;checks=0;corner_allocations=0
    leafvol=0
    for i,(D,t) in enumerate(zip(C['roots'],roots)):
        nodes={p:(i,j) for p,i,j in D['splits']}; leaves=dict(D['leaves'])
        assert len(nodes)==len(D['splits']) and len(leaves)==len(D['leaves']) and not(nodes.keys()&leaves.keys())
        def visit(path,p):
            nonlocal definitions,checks,corner_allocations,leafvol
            if path in nodes:
                a,b=nodes.pop(path);assert 0<=a<4 and 0<=b<4 and a!=b
                m=tuple((u+v)/2 for u,v in zip(p[a],p[b]));l=p.copy();r=p.copy();l[a]=m;r[b]=m
                assert volume6(l)==volume6(r)==volume6(p)/2
                visit(path+'0',l);visit(path+'1',r);return
            w=leaves.pop(path);type_name=w if isinstance(w,str) else 'mixture'
            J=[u+v for T,u,v in p];gap=[u-v for T,u,v in p];remain=[3-sum(v) for v in p]
            if type_name=='chart':
                assert all(T>u+v and 2-T+v>2*(u+v) for T,u,v in p)
                bound=F(17,25)
            elif type_name=='complement':
                assert max(J)<=1
                bound=1-(min(J)+min(gap)**2)/2
            elif type_name=='passive':
                assert min(J)>=1
                bound=max(J)/2
            elif type_name=='endpoint':
                cheap=max(F(0),min(*remain,*(1-T-(u-v)/2 for T,u,v in p)))
                short=max(F(0),max(T-(u+v)/2 for T,u,v in p))
                bound=max(u for T,u,v in p)*max(remain)-min(gap)*cheap+max(remain)*short
            else:
                assert type_name=='mixture' and w and len(w)==len(set(ID for ID,wt in w))
                assert all(type(wt)==int and wt>0 for ID,wt in w)
                assert sum(wt for ID,wt in w)==C['mixture_denominator']
                allocations=[([selector(capacities(v),ID) for v in p],F(wt,C['mixture_denominator'])) for ID,wt in w]
                definitions+=len(w);corner_allocations+=4*len(w);values=[]
                for a in range(4):
                    for b in range(a,4):
                        m=[F(0)]*6
                        for s,alpha in allocations:
                            m=[x+alpha*y for x,y in zip(m,models(s[a],s[b]))]
                        values+=m
                checks+=len(values);bound=max(values)
            assert bound<limit,(i,path,type_name,bound)
            counts[type_name]+=1
            energy=bound/36
            if type_name not in peak or energy>peak[type_name][0]:peak[type_name]=(energy,i,path)
            leafvol+=volume6(p)
        visit('',t);assert not nodes and not leaves
    assert leafvol==vol and sum(counts.values())==terminals
    return {'roots':7,'terminal_tetrahedra':sum(counts.values()),'domain_volume6':str(vol),
        'domain_volume_overlaps':0,'terminal_volume6':str(leafvol),'counts':dict(counts),
        'mixed_policy_terms':definitions,'feasible_corner_allocations':corner_allocations,
        'polarized_model_bounds':checks,'upper_bounds':{k:{'exact':str(v[0]),'decimal':float(v[0]),'root':v[1],'path':v[2]} for k,v in peak.items()},
        'global_middle_bound':str(max(x[0] for x in peak.values())),'strict_threshold':'1/50'}
if __name__=='__main__':
    p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('one-active-certificate.json')
    raw=p.read_bytes();result=replay(json.loads(raw));result['certificate_sha256']=sha256(raw).hexdigest()
    print(json.dumps(result,indent=2,sort_keys=True))

