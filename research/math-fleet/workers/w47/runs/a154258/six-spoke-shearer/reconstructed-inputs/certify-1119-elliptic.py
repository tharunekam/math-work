"""Replay the committed elliptic prefix and a PARI ECPP suffix using affine arithmetic."""
from ast import literal_eval
from functools import cache
from math import gcd, isqrt
from pathlib import Path
from random import Random
import json
import subprocess
import sys

base = Path(__file__).resolve().parent
prefix = json.loads((base / "1119-elliptic-prefix-29.json").read_text())
metadata = json.loads((base / "1119-partial-orders.json").read_text())
N = int(metadata["cofactor"])
assert prefix["subject"] == str(N) and len(prefix["path"]) == 29
endpoint = int(prefix["path"][-1]["order"]["q"])
assert len(str(endpoint)) == 945 and len(str(N)) == 1119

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

def gp_suffix(subject):
    path=Path("receipt/pari-suffix.txt").resolve()
    code=f'c=primecert({subject});\nif(type(c)!="t_VEC"||!primecertisvalid(c),error("invalid PARI certificate"));\nwrite("{path}",c);\nprint("PARI certificate accepted, links ",#c);\nquit\n'
    proc=subprocess.run(["gp","-fq","-s","512M","-D","parisizemax=5G"],input=code,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(proc.stdout,flush=True)
    if proc.returncode or "PARI certificate accepted" not in proc.stdout or not path.is_file():
        raise RuntimeError("PARI proof did not finish and validate")
    return literal_eval(path.read_text())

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

def verify_pari_suffix(suffix, expected):
    assembled=[]
    for n,t,s,a,P in suffix:
        m=n+1-t
        assert expected==n and t*t<4*n and s>0 and m%s==0
        q=m//s
        x,y=P; b=(y*y-x**3-a*x)%n
        Q=affine(n,a,b,(x%n,y%n),s)
        assert Q is not None
        assembled.append(link(n,q,a,b,*Q)); expected=q
    assert 1<expected<2**64
    lucas={};make_lucas(expected,lucas);verify_lucas(expected,lucas)
    return assembled,expected,lucas

def main():
    Path("receipt").mkdir(exist_ok=True)
    suffix=gp_suffix(endpoint)
    expected=N; assembled=[]
    for rec in prefix["path"]:
        row=rec["link"]; n,q,a,b,x,y=(int(row[k]) for k in ("n","q","a","b","x","y"))
        assert n==expected and q==int(rec["order"]["q"])
        assembled.append(link(n,q,a,b,x,y)); expected=q
    assert expected==endpoint
    suffix_links,expected,lucas=verify_pari_suffix(suffix,expected)
    assembled.extend(suffix_links)
    doc={"prime":str(N),"leaf":str(expected),"links":assembled,"lucas_leaf_certificate":lucas,"prefix_links":29,"pari_suffix_links":len(suffix),"source_prefix":"478b0f07ef69d63ee85c901795ab74b57804ed71","run":__import__("os").environ.get("GITHUB_RUN_ID")}
    Path("receipt/prime-1119-elliptic.json").write_text(json.dumps(doc,separators=(",",":"))+"\n")
    print(json.dumps({"subject_digits":len(str(N)),"elliptic_links":len(assembled),"pari_suffix_links":len(suffix),"lucas_leaf":str(expected),"lucas_nodes":len(lucas),"result":"prime"}),flush=True)

if __name__=="__main__":
    main()
