"""Exact exploratory integer-dual gates for a height-six corridor.

Depends on archived paper corridor lemmas. No root or Lean acceptance is claimed.
Only a completed backward room recurrence would establish the new corridor.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import Counter
from math import comb, ceil
import argparse, json, time

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / 'archive'
R4 = {int(k):F(v) for k,v in json.loads((ARCHIVE/'audit/height4-tight-room.json').read_text())['room'].items()}
R5 = {int(k):F(v) for k,v in json.loads((ARCHIVE/'resume-departure/height5_corridor.json').read_text())['room'].items()}
R5.update({int(k):F(v) for k,v in json.loads((HERE.parent/'height5-improvement/selected.json').read_text())['room'].items()})
R3 = {7:483,8:342,9:252,10:200,11:166,12:149,13:141,14:129,15:122,16:119,17:117}

def fingerprint_tail(s, m):
    D=(4**(2*m+1)-1)//3
    def cost(j):
        M=sum((m-i+1)*comb(j,i) for i in range(m+1))
        return D + 2*M*M + 2**(m+1)
    a=[cost(s+i) for i in range(2*m+1)]
    total=0
    while a:
        total+=a[0]
        a=[v-u for u,v in zip(a,a[1:])]
    return F(2*total,1<<s)

def room(h,j):
    if h<=2:return F(0)
    if h==3:return F(R3.get(j,116),1000) if j>=7 else None
    if h==4:return R4[min(j,36)] if j>=7 else None
    if h==5:
        if j<13:return None
        return R5[j] if j<=38 else fingerprint_tail(j,4)+max(R4[36],F(116,1000))
    raise ValueError(h)

def bitmap(vals):
    a=bytearray((max(vals,default=0)+8)//8)
    for v in vals:a[v//8]|=1<<(v%8)
    return int.from_bytes(a,'little')

@lru_cache(maxsize=2)
def mask_tables(bits):
    p=[1<<i for i in range(bits)]
    limit=1<<bits
    out=[]
    for w in range(1,6):
        vals=[sum(t) for j in range(w+1) for t in combinations(p,j)]
        out.append((w,bitmap(vals),bitmap([limit-v for v in vals])))
    return p,limit,out

def banned_prefix(s,bits,milli):
    B=1<<s
    powers,limit,tables=mask_tables(bits)
    clip=(1<<limit)-1
    banned=0
    protected=Counter()
    for w,forward,reverse in tables:
        for digits in combinations(powers,w):
            total=0
            for h,p in enumerate(reversed(digits),1):
                total+=p
                j=s-(p.bit_length()-1)
                charge=room(h,j)
                if (1<<h)*p>B or charge is None or 1000*(F(total,B)+charge)>=milli:
                    break
            else:
                banned |= (forward>>total)&clip
                banned |= (reverse>>(limit-total))&clip
                protected[w]+=1
    missing=(~banned)&clip&~1
    first=(missing&-missing).bit_length()-1 if missing else limit
    return banned,first,dict(protected)

def residuals(s):
    B=1<<s
    powers=[1<<i for i in range(s)]
    # Unique carried normal form: distinct digits below B and b copies of B.
    return sorted(sum(t)+b*B for i in range(6) for t in combinations(powers,i) for b in range(6-i))

def event_segments(E,W):
    events=Counter()
    for e in E:
        events[-e]+=1
        events[W-e]-=1
    xs=sorted(events)
    count=0
    result=[]
    for a,b in zip(xs,xs[1:]):
        count+=events[a]
        if count:result.append((a,b,count))
    return result

def weights(segments,d,shift):
    boundary={}
    inside=Counter()
    for a,b,v in segments:
        lo=(a+shift)//d
        hi=(b-1+shift)//d
        boundary[lo]=max(v,boundary.get(lo,0))
        if hi>lo:
            boundary[hi]=max(v,boundary.get(hi,0))
            if hi>lo+1:inside[v]+=hi-lo-1
    inside.update(boundary.values())
    return inside

def dual_bound(ws,K):
    if K==0:return sum(b*n for b,n in ws.items()),0
    den=64
    def score(p):
        return K*p+sum(n*(den*b*((den*b+p-1)//p)-p*((den*b+p-1)//p)*(((den*b+p-1)//p)-1)//2) for b,n in ws.items())
    lo,hi=1,den*max(ws)
    while hi-lo>6:
        a=lo+(hi-lo)//3
        b=hi-(hi-lo)//3
        if score(a)<=score(b):hi=b
        else:lo=a
    p=min(range(lo,hi+1),key=score)
    return score(p)//den,p

def search(s,bits,millis,emin,emax):
    E=residuals(s)
    expected=sum((6-i)*comb(s,i) for i in range(6))
    assert len(E)==expected and len(set(E))==expected
    segments={e:event_segments(E,(1<<(s-e))+1) for e in range(emin,emax+1)}
    found=[]
    for milli in millis:
        banned,d0,protected=banned_prefix(s,bits,milli)
        ds={d0}
        ds.update(1<<e for e in range(max(1,d0.bit_length()-1),bits+1))
        candidates=[]
        for d in sorted(ds):
            if d<2:continue
            K=2*(d-1-((banned&((1<<d)-1))&~1).bit_count())
            for e,seg in segments.items():
                W=(1<<(s-e))+1
                for shift in {0,d//2}:
                    ws=weights(seg,d,shift)
                    bound,price=dual_bound(ws,K)
                    if bound<W:
                        candidates.append({'s':s,'W':W,'d':d,'shift':shift,'bits':bits,'milli':milli,'K':K,'price':price,'denominator':64,'upper_bound':bound,'stage_charge':str(F(W+30,1<<s))})
        best=min(candidates,key=lambda r:(r['W'],r['milli'],r['upper_bound'])) if candidates else None
        found.append({'s':s,'milli':milli,'first_unbanned':d0,'protected':protected,'best':best})
        print(json.dumps(found[-1]),flush=True)
    return found

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--s',type=int,required=True)
    ap.add_argument('--bits',type=int,default=17)
    ap.add_argument('--millis',default='800,850,900')
    ap.add_argument('--emin',type=int,default=3)
    ap.add_argument('--emax',type=int,default=8)
    args=ap.parse_args()
    t=time.monotonic()
    rows=search(args.s,min(args.bits,args.s),[int(x) for x in args.millis.split(',')],args.emin,args.emax)
    record={'status':'exploratory exact integer gates; not a full corridor','seconds':time.monotonic()-t,'rows':rows,'root_solved':False}
    (HERE/f'stage-{args.s}.json').write_text(json.dumps(record,indent=2)+'\n')
