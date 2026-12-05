"""Exact dual triples, exceptional fixed marks and reciprocal transfer from the source group."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import prod,lcm
from collections import Counter
import json,sys
from strong import root,ec,add,neg,mul,halves,value,sext,normalize,PUBLISHED
from parameter_pool import keyabc

def test(abc,n,radius):
    six=sext(abc,n);D=prod(abc);d,e,f=six[3:];dual=(d,e,f);ds=prod(dual);rs=ec(abc);ts=ec(dual)
    S=(Q(1),root(value(rs,Q(1))));P=(Q(0),D)
    base=[P,*[(a*D,root(value(rs,a*D))) for a in abc[:2]]]
    # Include one half of each Kummer difference.
    gs=[P,*[halves(rs,add(rs,H,neg(P)))[0] for H in base[1:]]]
    tor=[None,S,neg(S)];tor=[add(rs,k,z) for k in tor for z in [None,*[(b,Q(0)) for b in rs]]]
    pts={}
    for word in product(range(-radius,radius+1),repeat=len(gs)):
        if sum(map(abs,word))>radius:continue
        Q0=None
        for w,g in zip(word,gs):Q0=add(rs,Q0,mul(rs,g,w))
        for T in tor:
            V=add(rs,Q0,T)
            if V and V[0]:pts[V[0]]=V
    def g(x):return prod(1+c*x for c in dual)
    allmarks={Q(0),*abc,-D}; fixed={}
    X=[t*D for t in dual];assert prod(x-1 for x in X)==-4*S[1]**2
    L0=prod(1-D*r for r in dual);assert L0==4*prod(1+a*b for a,b in [(abc[0],abc[1]),(abc[0],abc[2]),(abc[1],abc[2])])
    for r in rs:
        s=add(rs,(r,Q(0)),S)[0]
        if not s:continue
        old=-D/r;t=-D/s
        if r==1 or s==1:continue
        assert g(t)==g(old)*(t/old)**3*((s-1)/(r-1))**2
        fixed[str(t)]=root(t/old) is not None
        if fixed[str(t)]:allmarks.add(t)
    for x in pts:
        w=-D/x
        if root(g(w)) not in [None,Q(0)]:allmarks.add(w)
    assert all(root(g(z)) not in [None,Q(0)] for z in allmarks)
    old=sorted(allmarks); positive=sum(x>0 for x in old)
    distances=[ds*t for t in old];L=lcm(*(r.denominator for r in ts));sc=Q(L*L);br=[sc*r for r in ts]
    # The seeds include all literal persistent marks and at most seven low-height
    # transferred ordinates. The larger pool itself is always retained separately.
    ordering=sorted(allmarks-set([Q(0),*abc,-D]),key=lambda t:abs(t.numerator).bit_length()+t.denominator.bit_length())
    selected=list(dict.fromkeys([Q(0),*abc,-D,*ordering[:2]]));V=[(ds*x,root(value(ts,ds*x))) for x in selected]
    I,J,K=br;F=[-I*J*K,I*J+I*K+J*K,-I-J-K,1]
    curve=dict(F=list(map(str,F)),roots=list(map(str,br)),xs=[str(sc*X) for X,Y in V],ys=[str(L*sc*Y) for X,Y in V],raw=[str(sc*t) for t in distances])
    return dict(n=n,abc=list(map(str,abc)),dual=list(map(str,dual)),candidateSource=len(pts),fixed=fixed,retained=list(map(str,old)),positive=positive,curve=curve)
def main(path,radius):
    r=json.loads(Path(path).read_bytes());abcsets=[tuple(PUBLISHED[:3])];seen={keyabc(abcsets[0])}
    for v in r['special']:
        abc=tuple(map(Q,v['abc']));h=keyabc(abc)
        if h not in seen:seen.add(h);abcsets.append(abc)
    rows=[];curves=[];st=Counter()
    for abc in abcsets:
        for n in range(1,4):
            six=sext(abc,n)
            bits=max(max(v.denominator.bit_length(),abs(v.numerator).bit_length()) for v in six[3:])
            if bits>600:st['above600bit']+=1;continue
            row=test(abc,n,radius);cur=row.pop('curve');rows.append(row)
            curves.append(dict(uv=row['abc'][:2],n=n,k=3,curve=cur))
            st['models']+=1;st['source']+=row['candidateSource'];st['retained']+=len(row['retained']);st['positive6']+=row['positive']>=6
    print(json.dumps(dict(stats=dict(st),models=rows),separators=(',',':')))
    Path('dual-curve-input.json').write_text(json.dumps(curves,separators=(',',':')))
if __name__=='__main__':
    sys.set_int_max_str_digits(20000)
    main(sys.argv[1],int(sys.argv[2]))
