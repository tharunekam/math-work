"""Certify genuine competing primes for the explicit sparse-obstruction H2 inputs."""
from ast import literal_eval
from math import gcd, isqrt
from functools import cache
from pathlib import Path
from random import Random
import json
import os
import subprocess
import sys

def affine(n, a, b, point, multiplier):
    def add(P, Q):
        if P is None: return Q
        if Q is None: return P
        x,y = P
        u,v = Q
        if x == u:
            if (y+v) % n == 0: return None
            if y != v: raise ValueError("mixed cases over a proper divisor")
            numerator, denominator = 3*x*x+a, 2*y
        else:
            numerator, denominator = v-y, u-x
        slope = numerator * pow(denominator, -1, n) % n
        X = (slope*slope-x-u) % n
        Y = (slope*(x-X)-y) % n
        if (Y*Y-X*X*X-a*X-b)%n: raise ValueError("off curve")
        return X,Y
    out=None
    for bit in bin(multiplier)[2:]:
        out=add(out,out)
        if bit=="1": out=add(out,point)
    return out

def link(n,q,a,b,x,y):
    u=q-1
    assert 1<q<n and gcd(6*(4*a**3+27*b*b),n)==1 and (y*y-x**3-a*x-b)%n==0
    assert u*u>n and (u*u+n)**2>4*(u+2)**2*n
    assert affine(n,a,b,(x,y),q) is None
    return {key:str(val) for key,val in zip(("n","q","a","b","x","y"),(n,q,a%n,b%n,x%n,y%n))}

# Trial and Pollard rho only suggest divisors. The complete factorization and
# the Lucas witnesses are subsequently checked by a separate recursive pass.
def factors(n):
    if n==1: return []
    if n<100000:
        for p in range(2,isqrt(n)+1):
            if n%p==0:return [p]+factors(n//p)
        return [n]
    if probable(n):return [n]
    rand=Random(n)
    while True:
        a=rand.randrange(1,n); x=y=rand.randrange(1,n)
        d=1
        while d==1:
            x=(x*x+a)%n
            y=(y*y+a)%n; y=(y*y+a)%n
            d=gcd(x-y,n)
        if d<n:return factors(d)+factors(n//d)

def probable(n):
    if n<2:return False
    if n%2==0:return n==2
    d=n-1; h=0
    while d%2==0: d//=2; h+=1
    for a in [2,325,9375,28178,450775,9780504,1795265022]:
        if a%n==0: continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for j in range(1,h):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def make_lucas(n,rows):
    if n==2 or str(n) in rows:return
    primes=sorted(factors(n-1)); prod=1
    for p in primes:prod*=p
    assert prod==n-1
    entries=[]
    for p in sorted(set(primes)):
        make_lucas(p,rows)
        for a in range(2,n):
            if pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1:
                entries.append([p,primes.count(p),a]);break
        else:raise ValueError("missing Lucas witness")
    rows[str(n)]=entries

def verify_lucas(n,rows):
    if n==2:return
    assert 2<n<2**64
    prod=1
    for p,e,a in rows[str(n)]:
        assert 1<p<n and e>0 and 1<a<n
        verify_lucas(p,rows)
        assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1
        prod*=p**e
    assert prod==n-1


def fibonacci(i):
    a,b=0,1
    for _ in range(i): a,b=b,a+b
    return a

def certify(n, target):
    expression = f'c=primecert({n});\nif(type(c)!="t_VEC"||!primecertisvalid(c),error("invalid PARI certificate"));\nwrite("{target.resolve().as_posix()}",c);\nprint("Validated with PARI");\nquit\n'
    proc=subprocess.run(["gp","-fq","-s","400M","-D","parisizemax=4G"],input=expression,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if proc.returncode or "Validated with PARI" not in proc.stdout or not target.is_file(): raise RuntimeError(proc.stdout)
    expected=n
    links=[]
    for prime,trace,s,a,P in literal_eval(target.read_text()):
        order=prime+1-trace
        assert prime==expected and trace*trace<4*prime and s>0 and order%s==0
        q=order//s; x,y=P; b=(y*y-x**3-a*x)%prime
        Q=affine(prime,a,b,(x%prime,y%prime),s)
        assert Q is not None
        links.append(link(prime,q,a,b,*Q)); expected=q
    assert 1<expected<2**64
    lucas={};make_lucas(expected,lucas);verify_lucas(expected,lucas)
    return {"prime":str(n),"links":links,"leaf":str(expected),"lucas":lucas}

def main():
    folder=Path(__file__).resolve().parent
    radius,shard=map(int,sys.argv[1:3])
    roots=json.loads((folder/"proth-simultaneous.json").read_text())
    candidates=json.loads((folder/"prime-residual-candidates.json").read_text())
    orig=next(e for e in roots if e["B"]==radius)
    pool=next(e for e in candidates["roots"] if e["B"]==radius)
    m=int(orig["m"]); square=m*m; B=orig["B"]
    k=int(orig["k"]); power=2**orig["a"]
    assert 0<k<power and k%2==1 and m==k*power+1
    assert pow(orig["w"],(m-1)//2,m)==m-1 and str(m)==pool["m"]
    all_targets=set()
    for i in range(2,20):
        for j in range(2,20):
            a,b=fibonacci(i),fibonacci(j);u=a+b*b
            if u<=B and (a%2 or b%2):all_targets.add(u)
    expected=[e["u"] for g in pool["groups"] for e in g["rows"]]
    assert len(expected)==len(all_targets)==orig["targets"] and set(expected)==all_targets and 2*m+1>B
    receipt=Path("receipt");receipt.mkdir(exist_ok=True)
    checks=0
    for index,g in enumerate(pool["groups"]):
        if index//3!=shard:continue
        D=int(g["displacement"]);r=int(g["r"])
        assert D>B and r==square-D and 2<r<square and r%2
        for e in g["rows"]:
            i,j,s,t=[e[k] for k in ("i","j","s","t")]
            U=e["u"];assert min(i,j,s,t)>=2
            fi,fj,fs,ft=map(fibonacci,(i,j,s,t))
            assert U==fi+fj*fj and (fi%2 or fj%2) and (fs%2 or ft%2)
            assert square+U==r+fs+ft*ft and (square+U)<(m+1)**2
        cert=certify(r,receipt/f"pari-{B}-{index:02}.txt")
        doc={"radius":B,"prime_root":str(m),"proth":{"k":str(k),"exponent":orig["a"],"witness":orig["w"]},
            "displacement":str(D),"index":index,"addresses":g["rows"],"certificate":cert}
        path=receipt/f"competitor-{B}-{index:02}.json"
        path.write_text(json.dumps(doc,separators=(",",":"))+"\n")
        print(json.dumps({"file":path.name,"digits":len(str(r)),"targets":len(g["rows"]),"elliptic_links":len(cert["links"]),"result":"certified prime"}),flush=True)
        checks+=len(g["rows"])
    assert checks>0

if __name__=="__main__":main()
