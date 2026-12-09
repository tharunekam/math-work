"""High-mean cases with anonymous coordinates: exact bitset deficit audit."""
from verify27 import F,data
from math import gcd,lcm
from collections import Counter
from fractions import Fraction as Q
import json

def audit(ms,ww,k,stop_bad=1):
    ds,D,td,tail,mins=data(ms,ww,k)
    prefix=[0]
    for w,p,ws in ds:prefix.append(prefix[-1]+w)
    def upper(i,j):
        end=min(i+j,len(ds));return prefix[end]-prefix[i]+(j-end+i)*td
    # Enumerate prime sets using only maximum probabilities.
    def sets(i,chosen,total):
        j=k-len(chosen)
        if total+upper(i,j)<3*D:return
        if total+j*td>=3*D:yield chosen,j,total
        if j==0:return
        for t in range(i,len(ds)):
            w,p,ws=ds[t]
            if total+w+upper(t+1,j-1)<3*D:break
            yield from sets(t+1,chosen+[ds[t]],total+w)
    ns=Counter();nc=Counter();minmargin={};maxT=Counter();maxtries=0;bad=[]
    for chosen,j,total in sets(0,[],0):
        ns[j]+=1;P=[p for w,p,ws in chosen];T=lcm(6,*(len(F[p]) for p in P));maxT[j]=max(maxT[j],T)
        budget=total+j*td-3*D
        options=[[(a,w-x) for x,a in ws if w-x<=budget] for w,p,ws in chosen]
        # For no anonymous coords a short witness sample suffices, checked exactly.
        if j==0:
            us=[u for u in range(1,min(T,200)) if gcd(u,T)==1]
        else:
            us=[u for u in range(1,T) if gcd(u,T)==1]
        U=len(us);allbits=(1<<U)-1
        # Build byte arrays for each hit mask, then convert to integers. Each u has its own bit.
        masks=[]
        for p,opts in zip(P,options):
            d={a:[bytearray((U+7)//8) for m in ms] for a,x in opts}
            for i,u in enumerate(us):
                for mi,m in enumerate(ms):
                    v=F[p][m*u%len(F[p])]
                    if v in d:d[v][mi][i//8]|=1<<(i%8)
            masks.append({a:tuple(int.from_bytes(b,'little') for b in bs) for a,bs in d.items()})
        # Track masks for H<=0, H<=1, H<=2. For a new hit mask b,
        # next H<=h is old H<=h minus indices with a hit at exactly h.
        def walk(i,debt,states,aa):
            if i==len(P):
                nc[j]+=1
                if j==0:
                    if not any(s[2] for s in states):
                        bad.append((P,aa,j,'no sampled witness'))
                    return
                numerator=sum(w*sum(x.bit_count() for x in st) for w,st in zip(ww,states));denominator=sum(ww)*U
                margin=Q(numerator,denominator)-j*tail
                if j not in minmargin or margin<minmargin[j]:minmargin[j]=margin
                if margin<=0:bad.append((P,aa,j,str(margin)))
                return
            for a,d in options[i]:
                if debt+d>budget:continue
                new=[]
                for (x,y,z),b in zip(states,masks[i][a]):
                    nb=allbits^b
                    new.append((x&nb,(y&nb)|(x&b),(z&nb)|(y&b)))
                walk(i+1,debt+d,new,aa+[a])
                if len(bad)>=stop_bad:return
        walk(0,0,[(allbits,allbits,allbits) for m in ms],[])
        if len(bad)>=stop_bad:break
    return dict(k=k,prime_sets=dict(ns),cases=dict(nc),max_period=dict(maxT),min_margin={j:str(v) for j,v in minmargin.items()},bad=bad)
if __name__=='__main__':print(json.dumps(audit((3,6),(1,1),10),indent=2))
