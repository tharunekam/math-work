# W39 g83: independently recompute all registered pairs for <=1 prefix witnesses.
from math import comb, isqrt
from pathlib import Path
import sys
files=[Path(f) for f in sys.argv[1:]]
ns=[]
for f in files:
    for line in f.read_text().splitlines():
        row=line.split()
        if row[0]=='survivor' and int(row[2])<=1:
            ns.append((int(row[1]), int(row[2])))
assert len(set(n for n,b in ns))==len(ns) and ns
R=isqrt(max(n for n,b in ns)); a=bytearray(b'\x01')*(R+1);a[:2]=b'\x00\x00'
for q in range(2,isqrt(R)+1):
    if a[q]: a[q*q:R+1:q]=b'\x00'*((R-q*q)//q+1)
ps=[i for i in range(2,R+1) if a[i]]
H=268435456
D=0; all_pairs=0; total_indexed=0; mincount=10**9; mins=[]
for n,before in sorted(ns):
    fs=[];u,v=1,2;s=2
    while u<=n-4:
        fs.append((s,u));u,v=v,u+v;s+=1
    cs=[];t=1
    while True:
        c=comb(2*t,t)//(t+1)
        if c>n-4:break
        cs.append((t,c));t+=1
    pairs=0; good=[]; pref=set();pmap={}
    for s,f in fs:
        for t,c in cs:
            p=n-f-c
            if p<3:continue
            pairs+=1
            if not p&1:continue
            if p not in pmap:
                fac=0
                for q in ps:
                    if q*q>p:break
                    D+=1
                    if p%q==0:fac=q;break
                pmap[p]=fac==0
            if pmap[p]:
                assert 2<=s<=n+1 and 1<=t<=n
                good.append((s,t,p))
                if f+c<=H:pref.add(p)
    assert len(pref)==before and len(set(p for s,t,p in good))>=8
    all_pairs+=pairs;total_indexed+=len(good)
    distinct=len(set(p for s,t,p in good))
    if len(good)<mincount:mincount=len(good);mins=[n]
    elif len(good)==mincount:mins.append(n)
    print('target',n,'prefix',before,'eligible_pairs',pairs,'indexed',len(good),'distinct',distinct)
    for s,t,p in good:print('prime',n,s,t,p)
print('summary',len(ns),all_pairs,total_indexed,D,mincount,*mins)
