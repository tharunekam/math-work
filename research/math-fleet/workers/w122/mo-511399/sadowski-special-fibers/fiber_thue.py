"""Parametrize integral Kummer classes by primitive quartic Thue equations."""
import json,sys,subprocess
from itertools import combinations,permutations
from math import gcd,isqrt,prod
from functools import reduce
from pathlib import Path
from sympy import factorint,divisors
from paired_pell import data
from special_fiber_rank import gp
root=Path(__file__).resolve().parent
def det(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def square(v):a,b,c=v;return [a*a,2*a*b,b*b+2*a*c,2*b*c,c*c]
def value(v,x,y):return sum(a*x**(len(v)-1-i)*y**i for i,a in enumerate(v))
def prim(v):
    k=reduce(gcd,v);return k,[x//k for x in v]
def matrices(abc,ds):
    gs=[]
    for d in ds:
        a,b,c=abc;_,v=prim([(c-b)*d[0],(a-c)*d[1],(b-a)*d[2]])
        gs.append(v)
    code='forms='+str(gs)+';\n'+'''for(i=1,#forms,G=matdiagonal(forms[i]);S=qfsolve(G);if(type(S)!="t_COL",error("conic at ",S));for(j=0,3,T=qfparam(G,S,j); print(i,"|",vector(3,k,Vec(T[k,])))));\n'''
    p=subprocess.run([str(gp),'-fq','-s','48000000'],input=code,capture_output=True,text=True,timeout=180)
    assert not p.stderr and len(p.stdout.strip().splitlines())==4*len(ds),(p.stderr,p.stdout[-190:])
    out=[[] for _ in ds]
    for line in p.stdout.splitlines():
        i,v=line.split('|');i=int(i)-1;m=json.loads(v);g=reduce(gcd,sum(m,[]));m=[[w//g for w in r] for r in m]
        assert det(*m) and all(sum(a*value(v,x,1)**2 for a,v in zip(gs[i],m))==0 for x in range(5))
        if m not in out[i]:out[i].append(m)
    return out
def rhs(abc,ds,m):
    H=abs(det(*m))//reduce(gcd,(a[i]*b[j]-a[j]*b[i] for a,b in combinations(m,2) for i,j in combinations(range(3),2)))
    Gs=list(map(int,divisors(H)))
    gg=gcd(abc[1]-abc[0],abc[2]-abc[0])
    hs=[int(v) for v in divisors(gg) if gg%(v*v)==0]
    best=None
    for i,j in combinations(range(3),2):
        c,R=prim([abc[j]*ds[i]*x-abc[i]*ds[j]*y for x,y in zip(square(m[i]),square(m[j]))])
        if R[0]<0:c=-c;R=[-n for n in R]
        ns={((abc[j]-abc[i])*G*G)//(c*h*h) for G in Gs for h in hs if ((abc[j]-abc[i])*G*G)%(c*h*h)==0}
        score=(len(ns),max(map(abs,R)).bit_length())
        if best is None or score<best[0]:best=[score,dict(H=H,gcd_bound=gg,pair=[i,j],matrix=m,content=c,quartic=R,initial_rhs=sorted(ns))]
    return best
def sieve(r):
    ns=r['initial_rhs'];R=r['quartic'];stages=[]
    for m in (16,9,5,7,11,13,17,19,25,27,32,49,64,81,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        vals={value(R,x,y)%m for x in range(m) for y in range(m) if gcd(gcd(x,y),m)==1}
        ns=[n for n in ns if n%m in vals];stages.append([m,len(ns)])
        if not ns:break
    r['stages']=stages;r['remaining_rhs']=ns
def main():
    t=9932;S,abc,ds=data(t);mm=matrices(abc,ds);out=[]
    for i,(d,opts) in enumerate(zip(ds,mm)):
        values=[rhs(abc,d,m) for m in opts]
        for _,v in values:sieve(v)
        score,r=min(values,key=lambda v:(len(v[1]['remaining_rhs']),v[0]))
        r.update(id=i,squarefree=d,coefficients=abc);out.append(r)
        print(i,len(r['initial_rhs']),len(r['remaining_rhs']),r['H'].bit_length(),flush=True)
    (root/'fiber-thue-9932.jsonl').write_text(''.join(json.dumps(v,separators=(',',':'))+'\n' for v in out))
if __name__=='__main__':main()
