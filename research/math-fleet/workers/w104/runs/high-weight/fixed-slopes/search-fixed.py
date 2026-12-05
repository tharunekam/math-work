"""Search actual non-real differential fibers with the symbolic fixed-slope resultants."""
import argparse
import csv
import json
import random
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"resume-family"))
from slope5 import Field


def powers(K,x,n):
    v=[1]
    for _ in range(n):v.append(K.mul(v[-1],x))
    return v


def binom(a):
    i=a
    while True:
        yield i
        if i==0:break
        i=(i-1)&a


def add_one_branch(K,t,r,a):
    t2=K.sq(t)
    h=t2^t
    H=[0,2]
    for j in range(2,a+2):H.append((H[-1]^H[-2])<<1)
    uv=powers(K,t,a);hp=powers(K,h,a+1)
    # Input z=X+hω so z^l=Σ_(i≼l) X^i h^(l−i) ω^(l−i).
    real=[0]*(a+2)
    imag=[0]*(a+2)
    def add(l,c,e):
        for i in binom(l):
            w=(l-i)%3
            cc=K.mul(c,hp[l-i])
            ee=K.mul(e,hp[l-i])
            if w==0:
                real[i]^=cc;imag[i]^=ee
            elif w==1:
                real[i]^=ee;imag[i]^=cc^ee
            else:
                real[i]^=cc^ee;imag[i]^=cc
    add(a+1,r,1)
    for i in binom(a):
        for j in range(i+2):
            if H[i+1]>>j&1:add(a+1-j,uv[i],0)
    out=[]
    for z in K.roots(K.gcd(K.trim(real),K.trim(imag))):
        x=K.halftrace(z^t2)
        if x is not None:out.append((t*K.q+x)&~1)
    return out


def search(K,data,max_trials):
    a=data["a"];n=data["degree_in_t"]
    rs={int(k):v for k,v in data["nonzero_powers_of_b_squared_plus_b_by_t_degree"].items()}
    top=max(max(x) for x in rs.values())
    rng=random.Random(401119+K.p+10000*a)
    for i in range(max_trials):
        r=rng.randrange(K.q);norm=K.sq(r)^r^1
        val=powers(K,norm,top);tpoly=[0]*(n+1)
        for j,ls in rs.items():
            for e in ls:tpoly[j]^=val[e]
        ws=[]
        for t in K.roots(tpoly):
            if t in [0,1]:continue
            pairs=add_one_branch(K,t,r,a)
            checked=[]
            for x in pairs:
                if K.extpow(x,a*K.q-(a+1))^K.extpow(x^1,a*K.q-(a+1))==r+K.q:
                    checked.append(x)
            if checked:ws.append(min(checked))
            if len(ws)==3:return [a,K.p,K.poly,r,r+K.q,*sorted(ws),i+1]
    return None


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument('a',type=int);parser.add_argument('p',nargs='+',type=int)
    parser.add_argument('--trials',type=int,default=100)
    args=parser.parse_args()
    src=Path(__file__).with_name("resultants.jsonl")
    data=next(d for d in map(json.loads,src.open()) if d["a"]==args.a)
    w=csv.writer(sys.stdout,lineterminator='\n');w.writerow(["a","p","modulus","r","output","x0","x1","x2","trial"])
    for p in args.p:
        sol=search(Field(p),data,args.trials)
        if sol is None:print(f"no witness at p={p} in {args.trials} trials",file=sys.stderr)
        else:w.writerow(sol);sys.stdout.flush()
