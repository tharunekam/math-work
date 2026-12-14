import json
from fractions import Fraction as F
from itertools import product

counts=dict(pointwise_checks=0,sharp_pointwise=0,error_checks=0,block_checks=0,
            noncommuting_blocks=0,sharp_error_controls=0,full_ledgers=0,
            over_half_rank_ledgers=0,spectral_band_checks=0)
c=F(25,18); v=F(7,25); m=F(41209,390625); D=F(9,12500)
Q=lambda s:F(11,8)*s*s-F(3,8)*s**4
w=lambda s:c*s-c+1
gap=lambda s:Q(s)-max(0,w(s))
assert Q(v)==m and D/m==F(1125,164836)
for i in range(10001):
    s=F(i,10000); h=gap(s)+abs(w(s))
    assert h>=m
    counts['pointwise_checks']+=1; counts['sharp_pointwise']+=int(h==m)
    for j in range(11):
        e=F(j,10); assert m*e<=gap(s)+abs(w(s))*e
        counts['error_checks']+=1
for i in range(101):
    s=F(i,100); ks=[1-s,1+s]; ws=[int(k<F(18,25)) for k in ks]
    for l,r,h in product(range(5),range(5),range(-4,5)):
        t1,t2,z=F(l,4),F(r,4),F(h,16)
        if z*z>min(t1*t2,(1-t1)*(1-t2)): continue
        es=[1-t if a else t for a,t in zip(ws,[t1,t2])]
        V=sum(abs(1-c*k)*e for k,e in zip(ks,es)); S=gap(s)
        norm=(t1-ws[0])**2+(t2-ws[1])**2+2*z*z
        defect=t1+t2-t1*t1-t2*t2-2*z*z
        assert m*norm<=m*sum(es)<=S+V and m*defect<=S+V
        counts['block_checks']+=1; counts['noncommuting_blocks']+=int(z!=0 and ks[0]!=ks[1])
        counts['sharp_error_controls']+=int(m*sum(es)==S+V and sum(es)>0)
for rank in range(1,6):
    for sv in product([F(0),F(3,5),v,F(2,3),F(1)],repeat=rank):
        k=sum(s==1 for s in sv)
        for extra in [0,1,3]:
            n=2*rank-k+extra; ks=[F(0)]*extra+[F(2)]*k
            for s in sv:
                if s!=1: ks.extend([1-s,1+s])
            assert len(ks)==n
            S=sum(gap(s) for s in sv)
            ts=[F((i+rank)%5,4) for i in range(n)]
            es=[1-t if z<F(18,25) else t for z,t in zip(ks,ts)]
            V=sum(abs(1-c*z)*e for z,e in zip(ks,es))
            assert m*sum(es)<=S+V
            counts['full_ledgers']+=1; counts['over_half_rank_ledgers']+=int(2*rank>n)
for i in range(10001):
    t=F(i,10000); defect=t*(1-t)
    if F(1,4)<=t<=F(3,4): assert defect>=F(3,16)
    if t<=F(3,4): assert t<=4*defect
    if t>=F(1,4): assert 1-t<=4*defect
    counts['spectral_band_checks']+=1
assert F(16,3)*D/m==F(1500,41209)
assert F(9,20)-4*D/m==F(348381,824180)
assert 1-F(6659,12500)-4*D/m==F(226639269,515112500)
print(json.dumps(counts,sort_keys=True,indent=2))
