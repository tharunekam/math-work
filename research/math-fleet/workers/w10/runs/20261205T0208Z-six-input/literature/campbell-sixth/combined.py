"""Two exact Bernstein covers of all candidate sixth inputs for a fixed quintuple."""
from pathlib import Path
import json,sys
from hashlib import sha256
from collections import Counter
from math import isqrt,prod
from rolle import bern_t,cover
from free_slopes import bound,polynomial_flags,range_status,relation,cap,analyze

def flags_cover(five,upper):
    ff=polynomial_flags(five)
    flags=[list(map(int,reversed(f.all_coeffs()))) if f else [0] for f in ff];rr=[];boxes=0
    def rec(l,h):
        nonlocal boxes
        boxes+=1
        if l==h:
            if not range_status(ff,l):rr.append((l,h))
            return
        signs=[]
        for b in flags:
            if not any(b):signs.append(0);continue
            vals=bern_t(b,l,h)
            if min(vals)>0: signs.append(1)
            elif max(vals)<0:signs.append(-1)
            else:
                mid=(l+h)//2;rec(l,mid);rec(mid+1,h);return
        orient=next(x for x in reversed(signs) if x)
        if not(signs[0]*orient>0 and all(x*orient>=0 for x in signs[1:])):rr.append((l,h))
    rec(1,upper)
    merged=[]
    for l,h in rr:
        if merged and merged[-1][1]+1==l:merged[-1][1]=h
        else:merged.append([l,h])
    return merged,boxes
def work(five,model,limit):
    T=bound(five);active,n=flags_cover(five,T-1);rr,st=cover(five,active)
    remain=sum(h-l+1 for l,h in rr);s=Counter();hits=[]
    entry=dict(model=model,five=five,Tbound=T,flags=active,flagBoxes=n,flagCount=sum(h-l+1 for l,h in active),rolle=rr,rolleBoxes=st,remain=remain)
    if remain>limit:return dict(entry,status='incomplete-Rolle-candidate-range')
    for l,hi in rr:
        for t in range(l,hi+1):
            if t in five:continue
            xs=(*five,t);h=relation(xs)
            if h is None:continue
            M=cap(h);s['maxLeastSlope']=max(s['maxLeastSlope'],M)
            if M>limit:return dict(entry,status='incomplete-large-slope',t=t,cap=M)
            s['sextets']+=1;s['leastSlopes']+=M
            for a in range(1,M+1):
                g=prod(1+a*x for x in xs)
                if isqrt(g)**2!=g:continue
                d=dict(charts=0,positiveRatio=0,squareConstant=0,hits=[])
                s['squareProduct']+=1;analyze(xs,a,d);hits+=d.pop('hits');s.update(d)
    return dict(entry,status='complete',counts=dict(s),hits=hits)
if __name__=='__main__':
    p=Path(__file__).resolve().parents[2]/'published/table.json';digest=sha256(p.read_bytes()).hexdigest()
    for r in json.loads(p.read_bytes())[:-1]:
        v=tuple(x for x,y in r['marks']);print(json.dumps(dict(sourceSHA256=digest,**work(v,r['abc'],int(sys.argv[1]))),separators=(',',':')),flush=True)
