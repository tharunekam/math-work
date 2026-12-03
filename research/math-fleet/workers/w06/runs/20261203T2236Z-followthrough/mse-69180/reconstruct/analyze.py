"""Read the vZome-exported geometry. Store each golden integer as (constant, phi coefficient)."""
from itertools import combinations
from pathlib import Path
import json
import re

import networkx as nx
from flint import nmod_mat, fmpz_mat

DIR = Path(__file__).parent
Z = (0,0)

def add(x,y): return (x[0]+y[0], x[1]+y[1])
def sub(x,y): return (x[0]-y[0], x[1]-y[1])
def neg(x): return (-x[0],-x[1])
def mul(x,y): return (x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
def dot(v,w):
    s=Z
    for x,y in zip(v,w): s=add(s,mul(x,y))
    return s
def cross(u,v): return tuple(sub(mul(u[(i+1)%3],v[(i+2)%3]),mul(u[(i+2)%3],v[(i+1)%3])) for i in range(3))
def dif(u,v): return tuple(sub(x,y) for x,y in zip(u,v))
def zero(v):return all(x==Z for x in v)
def sign(x):
    a,b=x
    c=2*a+b
    if c>=0 and b>=0:return int(c>0 or b>0)
    if c<=0 and b<=0:return -int(c<0 or b<0)
    disc=c*c-5*b*b
    return (1 if c>0 else -1)*(1 if disc>0 else -1)
def coord(s): return tuple((int(a),int(b)) for b,a in re.findall(r'\((-?\d+),(-?\d+)\)',s))

def graph():
    vertices=[]; segments=[]
    for l in (DIR/'original.tsv').read_text().splitlines():
        k,*s=l.split('\t')
        if k=='V':vertices.append(coord(s[0]))
        else:segments.append((coord(s[0]),coord(s[1])))
    vs=sorted(vertices)
    assert len(vs)==len(set(vs))==57
    idx={v:i for i,v in enumerate(vs)}
    es=sorted({tuple(sorted((idx[u],idx[v]))) for u,v in segments})
    assert len(es)==len(segments)==171
    return vs,es

def brouwer():
    g=nx.Graph()
    for i in range(3):
        for j in range(19):
            for d in range(19):
                if pow(d,3,19)==pow(2,6*i,19):
                    g.add_edge((i,j),((i+1)%3,(j+d)%19))
    return g

def modulus_rank(vs,es):
    # phi = 8 mod 11 does not work; 4 and 8 are the two roots modulo 11.
    prime,root=1009, next(t for t in range(1009) if (t*t-t-1)%1009==0)
    rows=[]
    for u,v in es:
        direction=dif(vs[v],vs[u])
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            row=[0]*(3*len(vs));c=direction[k];e=direction[j]
            vals=[(v,j,c),(u,j,neg(c)),(u,k,e),(v,k,neg(e))]
            for vertex,axis,(a,b) in vals:row[3*vertex+axis]=a+b*root
            rows.append([x%prime for x in row])
    rank=nmod_mat(len(rows),len(rows[0]),sum(rows,[]),prime).rank()
    return dict(prime=prime,phi_image=root,rank=rank,dimensions=[len(rows),len(rows[0])])

def between(x,d,strict=False):
    # d is a positive denominator.
    return min(sign(x),sign(sub(d,x))) >= int(strict)

def collision(a,b,c,d):
    v,w,t=dif(b,a),dif(d,c),dif(c,a)
    n=cross(v,w)
    if zero(n):
        if not zero(cross(t,v)):return None
        axis=next(i for i,x in enumerate(v) if x!=Z)
        p,q=dot(t,v),dot(dif(d,a),v)
        if sign(sub(q,p))<0:p,q=q,p
        vv=dot(v,v)
        if sign(q)>=0 and sign(sub(vv,p))>=0:return 'collinear'
        return None
    if dot(t,n)!=Z:return None
    den=dot(n,n)
    s=dot(cross(t,w),n);r=dot(cross(t,v),n)
    if between(s,den) and between(r,den):
        return 'interior' if between(s,den,True) and between(r,den,True) else 'boundary'
    return None

def audit():
    vs,es=graph()
    ranked=modulus_rank(vs,es)
    print('modular rank',ranked,flush=True)
    g=nx.Graph();g.add_nodes_from(range(len(vs)));g.add_edges_from(es)
    iso=nx.algorithms.isomorphism.GraphMatcher(g,brouwer())
    ok=iso.is_isomorphic()
    print('isomorphic',ok,flush=True)
    mapping={str(i):list(v) for i,v in iso.mapping.items()} if ok else {}
    hits=[]
    for (i,(u,v)),(j,(q,s)) in combinations(enumerate(es),2):
        if {u,v}.isdisjoint((q,s)):
            hit=collision(vs[u],vs[v],vs[q],vs[s])
            if hit:hits.append((i,j,hit))
    clipped=[]
    for e,(u,v) in enumerate(es):
        delta=dif(vs[v],vs[u]);den=dot(delta,delta)
        for i,p in enumerate(vs):
            if i in (u,v):continue
            t=dif(p,vs[u])
            if zero(cross(delta,t)) and between(dot(t,delta),den,True):clipped.append((e,i))
    out=dict(basis='1,phi; phi^2=phi+1',vertices=vs,edges=es,brouwer_isomorphism=mapping,brouwer_isomorphic=ok,
             modular_rank=ranked,crossings=hits,clipped_vertices=clipped)
    (DIR/'geometry.json').write_text(json.dumps(out,indent=1)+'\n')
    print('crossing pairs',len(hits),'clipped vertices',len(clipped))
    assert ok
if __name__=='__main__':audit()
