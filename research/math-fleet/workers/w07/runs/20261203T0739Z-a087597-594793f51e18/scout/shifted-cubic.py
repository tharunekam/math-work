"""Exact interior-square test for n=(a*z^3+b*z+e)/3 with shifted-repdigit a."""
import argparse
from collections import Counter
from math import isqrt
import json,random,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'checker-environment/math-a087597'))
from multiscale_exact import local_q,qi
from endpoints import adic_endpoint
sys.path.insert(0,str(ROOT/'prize-audit/a087597-proof-review'))
from eventual_polynomial import construct,polynomial_square


def ir(n):
    r=isqrt(n)
    return r if r*r==n else None


def coeff(a,b,e):
    return [e*(e+3)//2,b*(2*e+3)//2,b*b//2,a*(2*e+3)//2,a*b,0,a*a//2]


def tails(n):
    out=[]
    for e in range(-n,n+1):
        x=1+8*adic_endpoint(e,3)
        if x.denominator!=1 or x<0:continue
        y=ir(x.numerator)
        if y is not None:out.append((e,y))
    return out


def search(lower,bmax,es,stats):
    found=[]
    for a in lower:
        for b in range(-(bmax//10)*10,bmax+1,10):
            if b==0:continue
            for sign in [-1,1]:
                q4=local_q((a*a//2)%9,a*b,sign)
                if q4%5:continue
                v=ir(q4//5)
                if v is None:continue
                stats['head']+=1
                if not v:
                    stats['zero_head']+=1
                    continue
                y2=2*v
                for e,t in es:
                    if (a+b+e)%3 or (2*e+3)*sign<0:continue
                    stats['paired']+=1
                    C=coeff(a,b,e)
                    q3=qi(C,3)
                    if q3%(5*v):continue
                    y1=q3//(5*v)
                    stats['integer_linear']+=1
                    q1=qi(C,1)
                    for y0 in (t,-t):
                        if 2*q1!=5*y1*y0:continue
                        stats['both_odd']+=1
                        q2=qi(C,2)
                        if 4*q2!=5*(y1*y1+2*y0*y2):continue
                        k,full=construct([e,b,0,a]);r=polynomial_square(full)
                        if r is None:raise AssertionError((a,b,e))
                        row=(a,b,e,y2,y1,y0,k,list(map(str,r)))
                        found.append(row);print('SOLUTION',row,flush=True)
    return found


def check(params):
    rng=random.Random(20261203)
    compared=0
    for _ in range(650):
        a=rng.choice(params);b=10*rng.randint(-500,500)
        e=3*rng.randint(-500,500)-(a+b)%3
        if not b:continue
        _,q=construct([e,b,0,a]);C=coeff(a,b,e)
        q=list(q)+[0]*7
        assert all(10*q[i]==qi(C,i) for i in range(1,5)),(a,b,e,q)
        assert q[0]==adic_endpoint(e,3)
        assert all(not q[i] for i in [5,6])
        compared+=1
    return compared


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--b',type=int,default=150000)
    p.add_argument('--e',type=int,default=150000)
    p.add_argument('--out',required=True)
    args=p.parse_args()
    pars=[10,20,40,100,200,400]
    crosschecks=check(pars)
    es=tails(args.e)
    print('tails',len(es),'crosscheck passed',flush=True)
    rows=[];sol=[]
    for a in pars:
        s=Counter()
        sol+=search([a],args.b,es,s)
        rows.append(dict(a=a,**s));print(rows[-1],flush=True)
    Path(args.out).write_text(json.dumps(dict(bmax=args.b,emax=args.e,stable_crosschecks=crosschecks,
        required_b_multiple=10,tail_count=len(es),counts=rows,solutions=sol),indent=2)+'\n')
