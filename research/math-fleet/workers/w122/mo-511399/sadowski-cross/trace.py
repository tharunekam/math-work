"""Fixed-shift trace bounds and exhaustive low-index checks over Q(sqrt(33))."""
import argparse
import json
import math
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from cross import K,SEEDS,sections,step

ZERO=(F(0),F(0)); ONE=(F(1),F(0)); UNIT=(F(1057),F(184))
ROOT=Path(__file__).resolve().parent


def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):
    return (x[0]*y[0]+33*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def scale(x,c):return x[0]*c,x[1]*c
def conj(x):return x[0],-x[1]
def upper(x):return abs(x[0])+6*abs(x[1])
def inverse(x):
    n=x[0]*x[0]-33*x[1]*x[1]
    return x[0]/n,-x[1]/n
def sign(x):
    a,b=x
    if b==0:return (a>0)-(a<0)
    if a==0 or (b>0)==(a>0):return (b>0)-(b<0)
    n=a*a-33*b*b
    return ((a>0)-(a<0))*((n>0)-(n<0))


def rational_root(a):
    if a<0:return None
    b=F(math.isqrt(a.numerator),math.isqrt(a.denominator))
    return b if b*b==a else None


def field_root(x):
    a,b=x
    norm=rational_root(a*a-33*b*b)
    assert norm is not None
    for n in (norm,-norm):
        c=rational_root((a+n)/2)
        if c:
            z=(c,b/(2*c))
            assert mul(z,z)==x
            return z if sign(z)>0 else scale(z,-1)
    c=rational_root(a/33)
    assert b==0 and c is not None
    return F(0),c


def constant(i):return {0:(F(i),F(0))} if i else {}


def plus(x,y):
    z=dict(x)
    for k,v in y.items():
        z[k]=add(z.get(k,ZERO),v)
        if z[k]==ZERO: del z[k]
    return z


def times(x,y):
    z={}
    for i,u in x.items():
        for j,v in y.items():
            z[i+j]=add(z.get(i+j,ZERO),mul(u,v))
    return {k:v for k,v in z.items() if v!=ZERO}


def scaled(x,c):return {k:scale(v,c) for k,v in x.items() if c and v!=ZERO}


def horner(x,coeff):
    z={}
    for c in coeff:z=plus(times(z,x),constant(c))
    return z


@lru_cache(None)
def unit(n):
    if n==0:return ONE
    if n<0:return conj(unit(-n))
    a=unit(n//2); a=mul(a,a)
    return mul(a,UNIT) if n%2 else a


@lru_cache(None)
def parameter_pair(seed,d):
    t,s=SEEDS[seed]
    c=scale(mul((F(33*t+23),F(s)),unit(d)),F(1,66))
    a={1:c,-1:conj(c),0:(F(-23,33),F(0))}
    v=mul(c,(F(0),F(1)))
    b={1:v,-1:conj(v)}
    return a,b


@lru_cache(None)
def donor_marks(seed,d):
    t,s=parameter_pair(seed,d)
    standard=horner(t,[21,13])
    return [t,horner(t,[4,1]),scaled(plus(standard,scaled(s,-3)),F(1,2)),
            scaled(plus(standard,scaled(s,3)),F(1,2)),
            times(horner(t,[16,20,5]),horner(t,[144,276,157,24]))]


@lru_cache(None)
def recv_coeff(seed):
    t,_=parameter_pair(seed,0)
    return (horner(t,[12,7]),horner(t,[12,19,8]))


def polynomial(r,d,section,shift):
    x=donor_marks(d,shift)[section]
    b,c=recv_coeff(r)
    return times(times(plus(x,constant(1)),plus(times(b,x),constant(1))),
                 plus(times(c,x),constant(1)))


def trace_bound(p):
    m=max(p)//2
    assert max(p)==2*m
    b={m:field_root(p[2*m])}
    denominator=inverse(scale(b[m],2))
    for i in range(m-1,-1,-1):
        coeff=p.get(m+i,ZERO)
        for j in range(i+1,m):
            coeff=sub(coeff,mul(b[j],b[m+i-j]))
        b[i]=mul(coeff,denominator)
    B=dict(b)
    B.update({-i:conj(v) for i,v in b.items() if i})
    residue=plus(p,scaled(times(B,B),-1))
    assert not residue or max(residue)<m
    # In the rational-constant case an exact polynomial square is a genuine section.
    if not residue and b[0][1]==0: return 0,True
    Q=math.lcm(*(f.denominator for bi in b.values() for f in bi))
    integer_part=Q*b[0][1]
    assert integer_part.denominator==1
    spacing_inverse=Q*(12*abs(integer_part.numerator)+1)
    E=upper(inverse(b[m]))
    tail=sum(upper(v) for i,v in B.items() if i<m)
    C=sum(upper(v) for v in residue.values())
    cutoff=max(F(1),2*E*tail,2*E*C*spacing_inverse)
    if b[0][1]==0:
        assert residue
        high=max(residue)
        cutoff=max(cutoff,upper(inverse(residue[high]))*sum(upper(v) for i,v in residue.items() if i<high))
    integer_ceiling=(cutoff.numerator+cutoff.denominator-1)//cutoff.denominator
    j=(integer_ceiling.bit_length()+10)//11
    assert (1<<(11*j))>cutoff
    return j,False


def point(seed,j):
    t,s=SEEDS[seed]
    p,q=unit(j)
    assert p.denominator==q.denominator==1
    a,b=p.numerator,q.numerator
    u=33*t+23
    return (a*u+33*b*s-23)//33,a*s+b*u


class Finite:
    def __init__(self):
        with np.load(ROOT/'cross.npz') as data:
            self.allowed={k:set(zip(j.tolist(),q.tolist())) for k,(j,q) in data.items()}
        self.max_checked_digits=0
    def check(self,r,d,s,shift,limit,identity):
        start=max(0,-shift)
        if identity:limit=start+3
        allowed=self.allowed[f'{r}{d}{s}']
        hits=[];direct=0
        for j in range(start,limit):
            k=j+shift
            if (j%K,k%K) not in allowed:
                assert not identity
                continue
            t,v=point(r,j)
            x=sections(*point(d,k))[s]
            assert x>0
            f=(x+1)*((12*t+7)*x+1)*((12*t*t+19*t+8)*x+1)
            is_hit=math.isqrt(f)**2==f
            direct+=1
            self.max_checked_digits=max(self.max_checked_digits,f.bit_length())
            if is_hit:
                own=sections(t,v)
                hits.append((j,k,own.index(x) if x in own else -1))
                if x not in own:
                    out=dict(receiver=r,donor=d,section=s,shift=shift,j=j,k=k,t=str(t),x=str(x),known=[str(z) for z in own])
                    print('SIX',json.dumps(out),flush=True)
                    (ROOT/f'six-{r}-{d}-{s}-{j}-{k}.json').write_text(json.dumps(out)+'\n')
            assert not identity or is_hit
        return direct,hits


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('bound',type=int)
    ap.add_argument('--output',default='trace.json')
    a=ap.parse_args()
    checker=Finite()
    rows=[]
    for shift in range(-a.bound,a.bound+1):
        for r in (0,1):
            for d in (0,1):
                if shift==0 and r==d:continue
                for s in range(5):
                    p=polynomial(r,d,s,shift)
                    cutoff,identity=trace_bound(p)
                    direct,hits=checker.check(r,d,s,shift,cutoff,identity)
                    rows.append([r,d,s,shift,cutoff,identity,direct,hits])
        if shift%4==0:print('shift',shift,'rows',len(rows),flush=True)
    (ROOT/a.output).write_text(json.dumps({'radius':a.bound,'keys':['receiver','donor','donor_section','donor_minus_receiver','first_excluded_j','square_identity','direct_finite_tests','hits_j_k_receiver_section'],'rows':rows},separators=(',',':'))+'\n')
    print('models',len(rows),'max_cutoff',max(v[4] for v in rows),'identities',sum(v[5] for v in rows),
          'direct',sum(v[6] for v in rows),'new',sum(e[2]<0 for v in rows for e in v[7]))

if __name__=='__main__':main()
