"""Exact sparse-half formula for every nonnegative ratio of the two ten-vertex fiber families."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json
from verify_sharp_ghosts import graph

ROOT=Path(__file__).resolve().parent
LEFT=(5,5,0)
RIGHT=(2,2,2)

def domain(a,b,kind):
    lo=F(0);hi=None
    u,v=5-a,5-b
    p,q=(1,0) if kind=='positive' else (0,1)
    for s,c in ((u,v),(p-u,q-v)):
        if s>0:lo=max(lo,F(-c,s))
        elif s<0:
            t=F(-c,s);hi=t if hi is None else min(hi,t)
        elif c<0:return None
    if hi is not None and lo>hi:return None
    return lo,hi

def dominates(coeff,reference,lo,hi):
    if hi is not None and lo>hi:return True
    a,b,c=(x-y for x,y in zip(coeff,reference))
    def val(t):return (a*t+b)*t+c
    if val(lo)<0:return False
    if hi is not None:
        if val(hi)<0:return False
    elif a<0 or (not a and b<0):return False
    if a>0:
        p=F(-b,2*a)
        if p>lo and (hi is None or p<hi) and val(p)<0:return False
    return True

def main():
    M=graph();V=range(10)
    pp=[sum(1<<j for j in M[i] if j<10) for i in V]
    gh=[sum(1<<(j-10) for j in M[10+i] if j>=10) for i in V]
    ph=[sum(1<<(j-10) for j in M[i] if j>=10) for i in V]
    hp=[sum(1<<j for j in M[10+i] if j<10) for i in V]
    tb=[[] for _ in range(11)];gb=[[] for _ in range(11)]
    for m in range(1024):
        ids=tuple(j for j in V if m>>j&1);empty=tuple(j for j in V if not m>>j&1)
        a=tuple((v&m).bit_count() for v in pp);b=tuple((v&m).bit_count() for v in gh)
        tb[len(ids)].append((ids,empty,sum(a[j] for j in ids)//2,a,tuple((v&m).bit_count() for v in hp)))
        gb[len(ids)].append((ids,empty,sum(b[j] for j in ids)//2,b,tuple((v&m).bit_count() for v in ph)))
    n=0;all_polys=0;decisions=Counter();digest=hashlib.sha256();classes=[]
    for a,b,kind in product(range(11),range(11),('positive','ghost')):
        dom=domain(a,b,kind)
        if dom is None or (a if kind=='positive' else b)==10:continue
        u,v=5-a,5-b;local=Counter()
        for t,nop,et,pt,ht in tb[a]:
            for j,nog,ej,hj,pj in gb[b]:
                cut=sum(pj[i] for i in t)
                empty,nT,nJ=(nop,pt,pj) if kind=='positive' else (nog,ht,hj)
                for p in empty:
                    local[et+u*nT[p],cut+u*nJ[p]+v*nT[p],ej+v*nJ[p]]+=1
        lo,hi=dom;cc=Counter()
        for coeff,count in sorted(local.items()):
            if dominates(coeff,LEFT,lo,hi):code='left'
            elif dominates(coeff,RIGHT,lo,hi):code='right'
            else:
                cut=F(1,2)
                assert dominates(coeff,LEFT,lo,cut if hi is None else min(hi,cut))
                assert dominates(coeff,RIGHT,max(lo,cut),hi)
                code='rational_split'
            cc[code]+=1
            digest.update((json.dumps([a,b,kind,list(coeff),count,code],separators=(',',':'))+'\n').encode())
        subtotal=sum(local.values());n+=subtotal;all_polys+=len(local);decisions.update(cc)
        classes.append(dict(full_positive=a,full_ghost=b,pivot=kind,domain=[str(lo),str(hi) if hi is not None else None],
                            policies=subtotal,distinct=len(local),decisions=dict(cc)))
    assert n==6850640 and all_polys==13628 and decisions['rational_split']==26
    half1=({1,3,5,7,9},{10,12,14,16,18});half2=({0,1,3,6,7},{10,11,13,16,17})
    for (t,j),high in [(half1,LEFT),(half2,RIGHT)]:
        assert len(t)==len(j)==5
        assert (sum(v in M[i] for i in t for v in t if i<v),sum(v in M[i] for i in t for v in j),
                sum(v in M[i] for i in j for v in j if i<v))==high
    return dict(physical_fiber_sizes=['A','B'],mass_positive='s=A/(A+B)',normalized_minimum='min(s/20,(1-s+s^2)/50)',
        switch_s='(7-sqrt(33))/4',unnormalized_minimum='min(5*A*(A+B),2*(A^2+A*B+B^2))',
        true_endpoint_policies=n,domain_tagged_coefficients=all_polys,decision_counts=dict(decisions),
        coefficient_census_sha256=digest.hexdigest(),domain_classes=classes,
        source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),ROOT/'verify_sharp_ghosts.py']})

if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,separators=(',',':')))
