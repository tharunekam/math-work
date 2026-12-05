"""DKMS 2R specializations, auxiliary 7-square torsion coset, exact six fixed mark sweep."""
from pathlib import Path
import sys, json
from fractions import Fraction as Q
from itertools import combinations
from math import prod, lcm
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'strong-pair'))
from strong import root,ec,value,add,mul,neg,normalize,halves

def source(t):
    m=t*t-6*t+1; p=t*t+6*t+1
    a=18*t*(t*t-1)/(m*p)
    b=(t-1)*p*p/(6*t*(t+1)*m)
    c=(t+1)*m*m/(6*t*(t-1)*p)
    return a,b,c

def aux(top):
    rs=list(map(Q,[-49,-1,0]));G=(Q(-28),Q(126));H=(Q(7),Q(56))
    assert mul(rs,H,4) is None and mul(rs,G,2)[0]==Q(1225,144)
    tors=[add(rs,mul(rs,H,j),T) for j in range(4) for T in [None,(Q(-1),Q(0))]]
    seen=set()
    for m in range(1,top+1):
        for T in tors:
            V=add(rs,mul(rs,G,m),T)
            if not V:continue
            v=root(V[0]/7)
            if v and v!=1: seen.add(max(v,1/v))
    return sorted(seen,key=lambda z:(max(z.denominator,z.numerator),z))

def package(dual,marks):
    rs=ec(dual);D=prod(dual);P=Q(0),D;G=[P]
    for v in marks[1:]:
        x=v*D; W=x,root(value(rs,x))
        H=halves(rs,add(rs,W,neg(P)))
        G.append(min(H,key=lambda V:abs(V[0].numerator).bit_length()+V[0].denominator.bit_length()) if H else W)
    u=lcm(*(r.denominator for r in rs)); r0,r1,r2=roots=[u*u*t for t in rs]
    F=[-r0*r1*r2,r0*r1+r1*r2+r0*r2,-sum(roots),1]
    return dict(F=list(map(str,F)), roots=list(map(str,roots)),xs=[str(X*u*u) for X,Y in G],ys=[str(Y*u**3) for X,Y in G],raw=[str(t*D*u*u) for t in marks])

def run(top,ncap,groupcap):
    rows=[];group=[];stats=Counter()
    for t in aux(top):
        a,b,c=A=source(t);D=prod(A);rs=ec(A);P=Q(0),D;S=Q(1),root(value(rs,Q(1)))
        assert S[1] and mul(rs,S,3) is None and all(root(1+i*j) for i,j in combinations(A,2))
        h=a*(1+b*c)/(1+a*(b+c-a));assert root(h/a)
        assert (1+a*(b+c-a))*(t*t-6*t+1)**2*(t*t+6*t+1)**2==(t*t+1)**2*(t*t+7)*(7*t*t+1)
        assert prod(A)==(t*t-1)/(2*t)
        marks=list(dict.fromkeys([Q(0),a,b,c,-D,h]))
        assert len(marks)==6
        summaries=[]
        for n in range(1,ncap+1):
            Z=mul(rs,P,2*n+1); orbit=[Z,add(rs,Z,S),add(rs,Z,neg(S))]
            if not all(orbit):continue
            dual=[V[0]/D for V in orbit]
            if len(set(dual))!=3 or not all(dual):continue
            assert all(root(1+i*j) is not None for i,j in combinations([*A,*dual],2))
            assert all(root(prod(1+x*i for i in dual)) for x in marks)
            v,k=normalize(ec(dual),[x*prod(dual) for x in marks]);stats.update(v);stats['models']+=1;stats['hits']+=len(k)
            H=max(max(abs(z.numerator).bit_length(),z.denominator.bit_length()) for z in dual)
            summaries.append(dict(n=n,coefficientMaxBits=H,**v,hits=k))
            if H<=groupcap:group.append(dict(uv=[str(t),'2R'],n=n,k=3,curve=package(dual,marks)))
        rows.append(dict(t=str(t),abc=list(map(str,A)),marks=list(map(str,marks)),cases=summaries));stats['parameters']+=1
    arg=dict(groupCap=groupcap,generatorCoefficient=top,oddPointIndex=ncap)
    return dict(bounds=arg,stats=dict(stats),groupModels=len(group),rows=rows),group
if __name__=='__main__':
    sys.set_int_max_str_digits(100000)
    z,gs=run(*(int(i) for i in sys.argv[1:4]))
    print(json.dumps(z,separators=(',',':')))
    Path('group-input.json').write_text(json.dumps(gs,separators=(',',':')))
