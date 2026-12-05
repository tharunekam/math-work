"""Global full-two-descent upper bound by an exhaustive p-adic disk classification."""
from collections import Counter
from functools import reduce
from itertools import combinations,product
from math import gcd,prod
from pathlib import Path
from sympy import factorint
import gzip,json,sys

def vp(n,p):
    v=0
    while n%p==0:n//=p;v+=1
    return v,n

def symbol(z,p):
    if p==0:return int(z<0)
    v,n=vp(z,p)
    if p==2:return v%2+2*({1:0,3:1,5:2,7:3}[n%8])
    return v%2+2*int(pow(n%p,(p-1)//2,p)!=1)

def insert(rows,x):
    while x:
        k=x.bit_length()-1
        if k not in rows:rows[k]=x;return True
        x^=rows[k]
    return False

def local(roots,p):
    dims=3 if p==2 else 2;image={0};cnt=0
    def check(zs):
        a,b,c=map(lambda z:symbol(z,p),zs)
        if a^b^c==0:image.add(a+(b<<dims))
    def tor(i):
        e=roots[i];return [prod(e-r for r in roots if r!=e) if r==e else e-r for r in roots]
    for i in range(3):check(tor(i))
    if p==2:
        for u in range(1,8,2):check([u-4*r for r in roots])
    def walk(a,k,I):
        nonlocal cnt
        if len(I)==1:
            i=I[0];e=roots[i]
            if all(k>=vp(e-r,p)[0]+(3 if p==2 else 1) for r in roots if r!=e):return
        m=p**k;N=p*m
        children={j:[] for j in {(roots[i]-a)//m%p for i in I}}
        for i in I:children[(roots[i]-a)//m%p].append(i)
        for j,indices in children.items():walk(a+j*m,k+1,indices)
        if p==2:
            for j in range(2):
                if j in children:continue
                for h in range(4):
                    w=a+j*m+h*N;check([w-e for e in roots]);cnt+=1
            return
        # Distinct child residues control the unknown unit bits of the active roots.
        # All other factors already have a fixed valuation and unit residue.
        want=set()
        for bits in product(range(2),repeat=len(children)):
            vals=[None]*3
            for (j,indices),bit in zip(children.items(),bits):
                for i in indices:vals[i]=k%2+2*bit
            for i in range(3):
                if vals[i] is None:vals[i]=symbol(a-roots[i],p)
            if vals[0]^vals[1]^vals[2]==0:want.add(vals[0]+(vals[1]<<dims))
        for j in range(p):
            if want<=image:break
            if j in children:continue
            w=a+j*m;check([w-e for e in roots]);cnt+=1
    walk(0,0,range(3))
    assert len(image) in (4,8) and all((a^b) in image for a in image for b in image)
    return dims,sorted(image),cnt

def bound(abc,maxp,cache):
    a,b,c=abc;e=(-a*b,-a*c,-b*c);pr=[]
    for i,h in enumerate(e):
        pr.append(set(factorint(abs(prod(h-z for z in e if z!=h)))))
    S=[-1]+sorted(set.union(*pr));n=len(S);rows={};places=[]
    for j,l in enumerate(S[1:],1):
        if l not in pr[0]:insert(rows,1<<j)
        if l not in pr[1]:insert(rows,1<<(n+j))
        if l not in pr[2]:insert(rows,(1<<j)|(1<<(n+j)))
    # Here e0>e1>e2. The two signs in (x-e0,x-e1) agree.
    insert(rows,1|(1<<n))
    for p in sorted({2}|set(S[1:])):
        if p>maxp:continue
        dims,img,count=local(e,p)
        annih=[t for t in range(1<<(2*dims)) if all((x&t).bit_count()%2==0 for x in img)]
        vals=[symbol(s,p) for s in S];cols=vals+[s<<dims for s in vals]
        for h in annih:insert(rows,sum(((h&x).bit_count()%2)<<i for i,x in enumerate(cols)))
        places.append([p,img,count])
    return dict(abc=abc,upper=2*n-len(rows)-2,places=places,primes=S[1:])

def main():
    maxp=int(sys.argv[3]);out=open(sys.argv[2],'w',buffering=1);cert={tuple(r['abc']):r for r in map(json.loads,open('independent-heights.jsonl'))};h=Counter()
    for line in open(sys.argv[1]):
        abc=tuple(map(int,line.split()));r=bound(abc,maxp,None);z=cert[abc]
        r['lower']=z['rank_before']+len(z['added'])-2;assert r['lower']<=r['upper'],r
        print(json.dumps(r,separators=(',',':')),file=out);h[(r['lower'],r['upper'])]+=1
    print('rank interval histogram',dict(sorted(h.items())))
if __name__=='__main__':main()
