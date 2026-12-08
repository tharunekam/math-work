from collections import Counter, defaultdict
from itertools import product
from math import gcd, lcm, prod, isqrt
import json
W=360360
T=lcm(W,720)
M0=32*45045
Q=(17,19,31,37,41)
M=M0*prod(Q)
names=('70l','10l*2^l','10l*5^l','10l^(l+1)')
def tau(x):
    return sum(1+(a*a!=x) for a in range(1,isqrt(x)+1) if x%a==0)
def endpoint(k,a,t,m):
    # for nonunits exponent remains positive and >= all prime-power valuations
    phi={8:4,9:6,5:4,7:6,11:10,13:12}.get(m,m-1)
    e=2*phi+(t-1)%phi
    l=2*phi+t%phi
    b=(70*a,10*a*pow(2,l,m),10*a*pow(5,l,m),10*pow(a,l+1,m))[k]
    return (3*pow(b,e,m)+2*pow(a,4,m)-2)%m
wheel=[Counter() for _ in names]
for a in range(1,T):
    if gcd(a,W)>1: continue
    for k in range(4):
        if all(endpoint(k,a,a,m)==0 for m in (8,9,5,7,11,13)):
            wheel[k][a%720]+=1
special={str(l):[names[k] for k in range(4) if all(endpoint(k,l,l,m)==0 for m in (8,9,5,7,11,13))] for l in Q}
# Base list is periodic in M0; max 2*tau(M) = 18432.
cut=2*tau(M)-3
v0=[0]+[2*tau(gcd(j,M0)) for j in range(1,cut+1)]
cache={}
def masks(cell):
    if cell in cache: return cache[cell]
    a,b,c=cell
    # direct first three-prime test and exact masks for two new primes
    forbid37=set();forbid41=set();forbidpair=set()
    for j in range(1,cut+1):
        v=v0[j]*2**((j%17==a)+(j%19==b)+(j%31==c))
        if v>j+2:
            cache[cell]=None;return None
        if 2*v>j+2:
            forbid37.add(j%37);forbid41.add(j%41)
        elif 4*v>j+2:
            forbidpair.add((j%37,j%41))
    cache[cell]=(forbid37,forbid41,forbidpair)
    return cache[cell]
out={}
for k,name in enumerate(names):
    base_rows=base_pass=base_weight=base_pweight=full_rows=full_pass=full_weight=full_pweight=0
    base_cells=set();base_pass_cells=set();full_pass_cells=set(); t_surv=Counter(); t_base=Counter()
    for t,w in sorted(wheel[k].items()):
        arrays=[Counter(endpoint(k,a,t,p) for a in range(1,p)) for p in Q]
        base_rows+=prod(p-1 for p in Q[:3]);base_weight+=w*prod(p-1 for p in Q[:3]);full_rows+=prod(p-1 for p in Q);full_weight+=w*prod(p-1 for p in Q)
        for cell in product(*(x.keys() for x in arrays[:3])):
            weight=prod(arrays[i][a] for i,a in enumerate(cell));base_cells.add(cell)
            m=masks(cell)
            if m is None: continue
            base_pass+=weight;base_pweight+=weight*w;base_pass_cells.add(cell);t_base[t]+=weight
            f37,f41,fp=m
            for d,e in product(arrays[3],arrays[4]):
                if d in f37 or e in f41 or (d,e) in fp: continue
                wt=weight*arrays[3][d]*arrays[4][e]
                full_pass+=wt;full_pweight+=wt*w;t_surv[t]+=wt;full_pass_cells.add(cell+(d,e))
    out[name]={'wheel':sum(wheel[k].values())//2,'base_rows':base_rows,'base_pass':base_pass,'base_weight':base_weight,'base_pweight':base_pweight,'base_cells':len(base_cells),'base_pass_cells':len(base_pass_cells),'full_rows':full_rows,'full_pass':full_pass,'full_weight':full_weight,'full_pweight':full_pweight,'full_pass_cells':len(full_pass_cells),'surviving17':sorted({x[0] for x in full_pass_cells}),'allowed_t':sorted(t_surv),'all_t':sorted(wheel[k]),'t_counts':dict(sorted(t_surv.items()))}
print(json.dumps({'M':M,'cutoff':cut,'period':T*prod(Q),'special':special,'results':out},sort_keys=True,separators=(',',':')))
