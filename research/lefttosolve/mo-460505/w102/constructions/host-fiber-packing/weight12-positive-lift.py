#!/usr/bin/env python3
"""Exact positive-variable lift obstruction for a weight-12 quotient roster.
Input JSON: anchor_lines: 37 objects {points:[4 labels],marks:[3 labels]};
residual_planes: 72 lists of four marked labels. Labels are the smaller ternary
integer representing v or -v, little-endian coordinates in F3^6.
A pass is only a necessary condition; zero-weight cap lifts and the full root
geometry are NOT certified. No numerical solver or external dependencies.
"""
import argparse,json,hashlib,random
from itertools import product,combinations
from collections import Counter
from pathlib import Path
D=6
V={i:tuple(i//3**j%3 for j in range(D)) for i in range(3**D)}
def enc(v):return sum((a%3)*3**i for i,a in enumerate(v))
def norm(i):return min(i,enc((-a for a in V[i])))
P={i for i in V if i and norm(i)==i}
assert len(P)==364

def span_map(basis):
    ans={}
    for c in product(range(3),repeat=len(basis)):
        x=enc(sum(cj*V[b][i] for cj,b in zip(c,basis)) for i in range(D))
        if x in ans:raise ValueError('dependent basis')
        ans[x]=c
    return ans

def subspace(basis):return {norm(i) for i in span_map(basis) if i}

def require(ok,message):
    if not ok:raise ValueError(message)

def rref(rows,n):
    a=[[x%3 for x in row] for row in rows]; require(all(len(row)==n for row in a),'bad row length')
    piv=[];r=0
    for j in range(n):
        k=next((i for i in range(r,len(a)) if a[i][j]),None)
        if k is None:continue
        a[r],a[k]=a[k],a[r];a[r]=[(a[r][j]*x)%3 for x in a[r]]
        for i in range(len(a)):
            if i!=r and a[i][j]:
                f=a[i][j];a[i]=[(x-f*y)%3 for x,y in zip(a[i],a[r])]
        piv.append(j);r+=1
    return a[:r],piv

def nullspace(rows,n):
    a,p=rref(rows,n); out=[]
    for j in range(n):
        if j in p:continue
        v=[0]*n;v[j]=1
        for i,k in enumerate(p):v[k]=-a[i][j]%3
        out.append(v)
    return out,p

def dot(a,b):return sum(x*y for x,y in zip(a,b))%3

def canonical(v):
    v=tuple(x%3 for x in v)
    f=next((x for x in v if x),0)
    return tuple(x*f%3 for x in v) if f else v

def projective_vectors(d):
    for i in range(d):
        for tail in product(range(3),repeat=d-i-1):yield (0,)*i+(1,)+tail

def small_span_obstruction(forms):
    # All four projective forms on a two-dimensional span cover its dual.
    keys=sorted(forms)
    for i,a in enumerate(keys):
        for b in keys[i+1:]:
            c=canonical(x+y for x,y in zip(a,b));d=canonical(x-y for x,y in zip(a,b))
            if c in forms and d in forms:return [a,b,c,d]
    return None

def build(data):
    require(len(data['anchor_lines'])==37,'expected 37 anchor lines')
    A=set();marks=set()
    for i,l in enumerate(data['anchor_lines']):
        p=set(l['points']);m=set(l['marks'])
        require(len(p)==4 and p<=P and len(m)==3 and m<=p,'bad anchor line '+str(i))
        require(subspace(sorted(p)[:2])==p,'nonlinear anchor line '+str(i))
        require(not p&A,'overlapping anchor lines');A|=p;marks|=m
    X=P-A;require(len(X)==216 and len(marks)==111,'bad quotient partition')
    require(len(data['residual_planes'])==72,'expected 72 residual planes')
    planes=[];rosters=[];maps=[];seen=set();inc=Counter();exterior={x:[] for x in X}
    for i,row in enumerate(data['residual_planes']):
        q=sorted(set(row));require(len(q)==4 and set(q)<=marks,'invalid quadrangle '+str(i))
        for triple in combinations(q,3):span_map(triple)
        mp=span_map(q[:3]);R={norm(x) for x in mp if x}
        require(len(R)==13 and R&A==set(q),'bad residual plane '+str(i))
        key=tuple(sorted(R));require(key not in seen,'duplicate projected plane');seen.add(key)
        for x in q:inc[x]+=1
        for x in R&X:exterior[x].append(i)
        planes.append(R);rosters.append(q);maps.append(mp)
    require(all(v%3==0 for v in inc.values()),'marked multiplicity not divisible by 3')
    require(all(len(v)==3 for v in exterior.values()),'exterior multiplicity not 3')
    weights={x:v//3 for x,v in inc.items()};require(sum(weights.values())==96,'bad residual weight sum')
    require(all(v<=12 for v in weights.values()),'weight > 12')
    B=0;Dhist=[0]*4
    for i,j in combinations(range(72),2):
        I=planes[i]&planes[j]
        require(len(I) in (0,1,4),'bad plane intersection')
        require(len(I&marks)<=1,'pair shares two marked points')
        if len(I)==4:
            require(len(I&marks)==1,'shared projected line has no unique mark');B+=1
    O=sum(w%2 for w in weights.values())
    bound=144-min(max(3*u,O//2-2*u) for u in range(25))
    require(B<=bound,'tangent parity bound fails')
    Q=144+sum(w*w for w in weights.values())
    pos=sorted(weights);index={x:i for i,x in enumerate(pos)};n=len(pos)
    def form(i,x):
        row=[0]*n
        for b,c in zip(rosters[i][:3],maps[i][x]):row[index[b]]=c
        return row
    E=[];F=[];enames=[];fnames=[]
    for i,q in enumerate(rosters):
        row=form(i,q[3]);row[index[q[3]]]=(row[index[q[3]]]-1)%3
        E.append(row);enames.append(['quadrangle',i])
    for x in sorted(X):
        i,j,k=exterior[x];a,b,c=[form(r,x) for r in (i,j,k)]
        E.append([(u+v+w)%3 for u,v,w in zip(a,b,c)]);enames.append(['exterior_sum',x,i,j,k])
        F.append([(u-v)%3 for u,v in zip(a,b)]);fnames.append(['exterior_distinct',x,i,j])
    triples=set()
    for a,b in combinations(pos,2):
        for c in subspace([a,b])&set(pos)-{a,b}:triples.add(tuple(sorted((a,b,c))))
    for a,b,c in sorted(triples):
        u,v=span_map([a,b])[c];assert u and v
        row=[0]*n;row[index[c]]=1;row[index[a]]=-u%3;row[index[b]]=-v%3
        F.append(row);fnames.append(['positive_cap',a,b,c])
    G=[[V[x][j] for x in pos] for j in range(D)]
    require(len(rref(G,n)[1])==D,'positive points do not span quotient')
    require(all(dot(row,g)==0 for row in E+F for g in G),'internal gauge invariance failure')
    gaugecols=rref(G,n)[1]
    gauge=[]
    for j in gaugecols:row=[0]*n;row[j]=1;gauge.append(row)
    rank=len(rref(E,n)[1]);N,piv=nullspace(E+gauge,n)
    require(len(N)==n-rank-D,'gauge dimension mismatch')
    forms={}
    result={'n_positive':n,'weights':dict(Counter(weights.values())),'Q':Q,'B':B,'B_bound':bound,'odd_weights':O,'equations':len(E),'nonzero_forms':len(F),'rank':rank,'gauge_coordinates':[pos[j] for j in gaugecols],'quotient_solution_dimension':len(N),'positive_cap_triples':len(triples),'matrix_sha256':hashlib.sha256(json.dumps({'pos':pos,'E':E,'F':F},separators=(',',':')).encode()).hexdigest()}
    for row,name in zip(F,fnames):
        f=canonical(dot(row,z) for z in N)
        if not any(f):return result|{'status':'EXCLUDED_ZERO_FORM','witness':name}
        forms.setdefault(f,name)
    return result|{'status':'UNDECIDED','restricted_forms':len(forms)},forms,N

def evaluate(data,max_dim=8):
    out=build(data)
    if isinstance(out,dict):return out
    result,forms,N=out
    obs=small_span_obstruction(forms)
    if obs:return result|{'status':'EXCLUDED_FOUR_FORMS','witness':[{'form':v,'source':forms[v]} for v in obs]}
    d=len(N)
    if d>max_dim:return result|{'status':'POSITIVE_RANK_TEST_PASSES_ONLY','exhaustive':False}
    tested=0;surv=0;first=None
    for v in projective_vectors(d):
        tested+=1
        if all(dot(v,f) for f in forms):
            surv+=1
            if first is None:first=v
    return result|{'status':'POSITIVE_TEST_PASSES_ONLY' if surv else 'EXCLUDED_EXHAUSTIVE_POSITIVE_LIFT','exhaustive':True,'projective_tested':tested,'projective_survivors':surv,'first_quotient_solution':first}

def self_test():
    rng=random.Random(460505);matrices=0
    for n in range(1,6):
        for rep in range(40):
            E=[[rng.randrange(3) for _ in range(n)] for _ in range(rng.randrange(7))];N,p=nullspace(E,n)
            actual={v for v in product(range(3),repeat=n) if all(not dot(v,e) for e in E)}
            generated={tuple(sum(cj*v[i] for cj,v in zip(c,N))%3 for i in range(n)) for c in product(range(3),repeat=len(N))}
            assert actual==generated and len(N)+len(p)==n;matrices+=1
    # Independent exhaustive physical spans for 200 random coordinate pairs.
    p=sorted(P)
    for _ in range(200):
        a,b=rng.sample(p,2);S=subspace([a,b]);assert len(S)==4
        for c in S-{a,b}:
            x,y=span_map([a,b])[c];assert x and y
            assert all((x*V[a][j]+y*V[b][j]-V[c][j])%3==0 for j in range(D))
    for z in product(range(3),repeat=3):assert (sum(z)%3==0 and z[0]!=z[1])==(len(set(z))==3)
    checked=0
    for d in range(1,5):
        v=list(projective_vectors(d));assert len(v)==(3**d-1)//2
        for _ in range(100):
            f={x:[] for x in rng.sample(v,rng.randrange(len(v)+1))};obs=small_span_obstruction(f)
            if obs:assert len(set(obs))==4 and not any(all(dot(x,y) for y in f) for x in v)
            checked+=1
    print(json.dumps({'self_test':'passed','exact_nullspace_comparisons':matrices,'physical_pair_spans':200,'ternary_triples':27,'random_projective_form_sets':checked,'note':'No full roster evaluated.'},indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('roster',nargs='?');p.add_argument('--self-test',action='store_true');p.add_argument('--max-projective-dim',type=int,default=8);a=p.parse_args()
    if a.self_test:self_test()
    else:
        if not a.roster:p.error('supply a roster or --self-test')
        try:print(json.dumps(evaluate(json.loads(Path(a.roster).read_text()),a.max_projective_dim),indent=2))
        except ValueError as e:print(json.dumps({'status':'EXCLUDED_INVALID_QUOTIENT_ROSTER','reason':str(e)},indent=2))
