"""Exact index-two Vega degree/equality-locus separation. Replay needs only Python itself."""
from collections import Counter
from fractions import Fraction as Q
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ROWS = (300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392)
KEYS = (0,8,4096,4104)
U = tuple(range(13))
FIFTH, THIRD = Q(1,5), Q(1,3)


def edge(i,j):
    return (ROWS[i]>>j)&1


def products(vs):
    found={}
    for b in range(1<<len(vs)):
        if b.bit_count()<5:
            continue
        m=sum(1<<v for j,v in enumerate(vs) if b>>j&1)
        twin={}
        for v in vs:
            if m>>v&1:
                twin.setdefault(ROWS[v]&m,[]).append(v)
        classes=list(twin.values())
        if len(classes)==5 and all(sum(edge(g[0],h[0]) for h in classes)==2 for g in classes):
            found[m]=classes
    return {m:c for m,c in found.items() if not any(t!=m and m&t==m for t in found)}


def three_colorable(vs):
    def search(p):
        if len(p)==len(vs):
            return True
        def options(v):
            return {0,1,2}-{c for i,c in p.items() if edge(i,v)}
        j=min((v for v in vs if v not in p),key=lambda v:(len(options(v)),-sum(edge(v,u) for u in vs),v))
        return any(search({**p,j:c}) for c in options(j))
    return search({})


def generate():
    import numpy as np
    from scipy.optimize import linprog
    def sparse(x,labels):
        qs=[Q(float(a)).limit_denominator(1000000) for a in x]
        return {str(v):str(q) for v,q in zip(labels,qs) if q}
    result={}
    full=products(U)
    for k in KEYS:
        vs=[v for v in U if not k>>v&1]
        n=len(vs)
        A=np.array([[edge(i,j) for j in vs] for i in vs])
        degree_rows=[]
        for m,gs in products(vs).items():
            C=np.array([[int(v in g) for v in vs] for g in gs])
            p=linprog([0]*n+[-1],A_ub=np.c_[-A,np.ones(n)],b_ub=np.zeros(n),
                A_eq=np.c_[C,np.zeros(5)],b_eq=np.ones(5)/5,
                bounds=[(0,None) if m>>v&1 else (0,0) for v in vs]+[(0,None)],method='highs')
            assert p.success
            degree_rows.append(dict(mask=m,w=sparse(p.x[:-1],vs),degree_dual=sparse(-p.ineqlin.marginals,vs)))
        distance_rows=[]
        for m,gs in full.items():
            C=np.array([[int(v in g) for v in vs] for g in gs])
            P=np.block([[-A,np.zeros((n,5))],[-C,np.eye(5)],[np.zeros((5,n)),np.eye(5)]])
            rhs=[-1/3]*n+[0]*5+[1/5]*5
            p=linprog([0]*n+[-1]*5,A_ub=P,b_ub=rhs,A_eq=[[1]*n+[0]*5],b_eq=[1],bounds=(0,None),method='highs')
            assert p.success
            a=Q(float(-p.eqlin.marginals[0])).limit_denominator(10**6)
            distance_rows.append(dict(mask=m,w=sparse(p.x[:n],vs),retention_dual=sparse(-p.ineqlin.marginals,range(n+10)),mass_dual=str(a)))
        result[str(k)]=dict(degree=degree_rows,distance=distance_rows)
    return result


def vector(record,name,labels):
    values={int(j):Q(x) for j,x in record[name].items()}
    assert set(values)<=set(labels) and all(q>0 for q in values.values())
    return {i:values.get(i,Q(0)) for i in labels}


def mass(w,labels):
    return sum(w.get(v,Q(0)) for v in labels)


def degree(w,v):
    return sum(q for u,q in w.items() if edge(v,u))


def check_degree(r,vs,gs):
    w=vector(r,'w',vs)
    y=vector(r,'degree_dual',vs)
    assert mass(w,vs)==mass(y,vs)==1 and all(mass(w,g)==FIFTH for g in gs)
    bound=FIFTH*sum(max(degree(y,v) for v in g) for g in gs)
    assert min(degree(w,v) for v in vs)==bound
    return bound


def check_distance(r,vs,gs):
    n=len(vs)
    w=vector(r,'w',vs)
    y=vector(r,'retention_dual',range(n+10))
    a=Q(r['mass_dual'])
    assert mass(w,vs)==1 and all(degree(w,v)>=THIRD for v in vs)
    for v in vs:
        assert (a-sum(y[j]*edge(v,u) for j,u in enumerate(vs))
                -sum(y[n+i] for i,g in enumerate(gs) if v in g))>=0
    assert all(y[n+i]+y[n+5+i]>=1 for i in range(5))
    upper=a-THIRD*sum(y[i] for i in range(n))+FIFTH*sum(y[n+5+i] for i in range(5))
    assert upper==sum(min(mass(w,g),FIFTH) for g in gs)
    return 1-upper


def verify(data):
    assert all(edge(i,j)==edge(j,i) for i in U for j in U)
    assert all(not edge(i,i) for i in U)
    assert all(not ROWS[i]&ROWS[j] for i in U for j in U if edge(i,j))
    full=products(U)
    assert len(full)==42 and set(data)==set(map(str,KEYS))
    cases=[]
    for k,expected in zip(KEYS,(Q(1,4),Q(1,4),Q(1,4),Q(1,5))):
        vs=[v for v in U if not k>>v&1]
        local=products(vs)
        assert not three_colorable(vs)
        def check(block,ps,fn):
            rs=data[str(k)][block]
            assert {r['mask'] for r in rs}==set(ps) and len(rs)==len(ps)
            return Counter(str(fn(r,vs,ps[r['mask']])) for r in rs)
        deg=check('degree',local,check_degree)
        dist=check('distance',full,check_distance)
        assert max(map(Q,deg))==expected and min(map(Q,dist))==Q(4,15)
        cases.append(dict(deleted=[v for v in U if k>>v&1],maximal_products=len(local),three_colorable=False,
            degree_counts=dict(deg),maximum_equality_degree=str(expected),distance_counts=dict(dist),
            minimum_total_variation='4/15',minimum_l1='8/15'))
    return dict(original_rows=ROWS,undirected_edges=sum(v.bit_count() for v in ROWS)//2,
        degree_certificates=sum(v['maximal_products'] for v in cases),distance_certificates=4*len(full),cases=cases)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true',help='Discover rational witnesses using SciPy.')
    args=parser.parse_args()
    packet=ROOT/'certificates.json'
    if args.generate:
        data=generate()
        verify(data)
        packet.write_text(json.dumps(data,separators=(',',':'))+'\n')
    receipt=verify(json.loads(packet.read_bytes()))
    receipt['sha256']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),packet)}
    print(json.dumps(receipt,sort_keys=True,indent=2))
