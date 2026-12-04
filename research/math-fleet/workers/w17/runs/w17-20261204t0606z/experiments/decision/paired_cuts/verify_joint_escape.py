"""Exact replay of one uncovered weighting and its actual sparse half."""
import base64, gzip, json
from fractions import Fraction as F
from functools import reduce
from operator import or_
from pathlib import Path
import struct
import sys
from equality_face import N,MEM,INDS,MAXI,ALL
P=Path(__file__).resolve().parent
def groups(s):
    U=sum(1<<i for i,v in enumerate(s) if v)
    parts={}
    for i in MEM(U):parts[N[i]&U]=parts.get(N[i]&U,0)|(1<<i)
    seeds=list(parts.values());h=[sum(s[v] for v in MEM(k)) for k in seeds]
    forbidden=[sum(1<<j for j,d in enumerate(seeds) if not d&N[MEM(k)[0]]) for k in seeds]
    unused=MEM(ALL^U);out=set()
    for order in [unused,list(reversed(unused))]:
        for rev in [False,True]:
            cs=seeds.copy()
            for u in order:
                ks=[k for k in range(len(cs)) if all(not(N[u]&cs[j]) for j in MEM(forbidden[k]))]
                if ks:cs[(min if rev else max)(ks,key=lambda k:h[k]/cs[k].bit_count())]|=1<<u
            out.add(tuple(zip(cs,h)))
    return out
data=json.loads((P/'joint-escape.json').read_text());a=data['weights'];f=data['actualHalf']
D=sum(a);w=[F(i,D) for i in a];m=lambda mask:sum((w[i] for i in MEM(mask)),F(0))
assert all(i>0 for i in a) and all(0<=s<=u for s,u in zip(f,a)) and 2*sum(f)==D
q=F(sum(f[i]*f[j] for i in range(16) for j in MEM(N[i])),D**2);assert 25*q<1
hs=[int(l.split()[0]) for l in (P/'vega-c5-hom-maxima.txt').read_text().splitlines()]
maxHeavy=(F(0),0);bestWorst=(F(10),0);bestGreedy=(F(10),0);antiPass=0
for i in INDS:
    x=m(i);r=F(1,2)-x;T=ALL^reduce(or_,[N[v] for v in MEM(i)],i)
    maxHeavy=max(maxHeavy,(m(T)*(x-F(1,10)),i))
    antiPass+=(x>=F(11,50) and x+m(T)>=F(1,2))
    rem=r;ec=F(0)
    for price,t in sorted((m(i&N[v]),w[v]) for v in MEM(ALL^i)):
        y=min(rem,t);ec+=y*price;rem-=y
        if not rem:break
    bestWorst=min(bestWorst,(2*r*price+r*r/2,i));bestGreedy=min(bestGreedy,(2*ec+r*r/2,i))
assert maxHeavy[0]<F(1,25) and antiPass==0 and bestWorst[0]>F(1,25) and bestGreedy[0]<F(1,25)
cycles=[c for c in range(65536) if c.bit_count()==5 and all((N[v]&c).bit_count()==2 for v in MEM(c))]
scores=[];literal=0
for c in cycles:
    bad=sum(1<<v for v in range(16) if (N[v]&c).bit_count()<=1)
    scores.append(13*m(bad)+6*m(ALL^(c|bad)))
    literal+=all(w[v]>=F(9,50) for v in MEM(c)) and m(ALL^c)<=F(1,20)
assert min(scores)>F(2,5) and not literal
blob=base64.b64decode(data['halfBankGzipBase64']);raw=gzip.decompress(blob)
rows=0;total=0
for s in struct.iter_unpack('<16H',raw):
    assert sum(s)==500
    for cs in groups(s):
        q_upper=sum(h*g for c,h in cs for d,g in cs if any(N[v]&d for v in MEM(c)))
        assert q_upper<=40000 and any(1000*m(c)<h for c,h in cs)
        total+=1
    rows+=1
print('half_bank',rows,'profiles_all_evaded',total,'alpha',max(map(m,MAXI)),'max_degree',max(map(m,N)),'min_C5_deletion',min(m(ALL^c) for c in hs))
print('max_heavy',maxHeavy,'min_common_Mantel',bestWorst,'min_weighted_Mantel',bestGreedy,'min_13e_plus_6tau',min(scores),'actual_Q',q)
