from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import json

sets=0
shifts=0
saturated=0
for m in range(14):
    for A in combinations(range(13),m):
        triples=[sum(x) for x in combinations_with_replacement(A,3)]
        if len(triples)!=len(set(triples)): continue
        sets+=1
        D=Counter(a-b for a,b in product(A,repeat=2))
        r4=Counter(a+b-c-d for a,b,c,d in product(A,repeat=4))
        assert r4[0]==2*m*m-m
        for d in D:
            if d: assert r4[d]==4*m-4
        assert sum(n*r4[t] for t,n in D.items())+9*m*m==6*m**3+4*m
        pairs=list(combinations_with_replacement(A,2))
        for t,R in r4.items():
            if t in D: continue
            shifts+=1
            reps=[(p,q) for p in pairs for q in pairs if sum(p)-sum(q)==t]
            k=i=j=z=0
            pos=[]
            neg=[]
            rptpos=[]
            rptneg=[]
            for p,q in reps:
                pp=p[0]==p[1]
                qq=q[0]==q[1]
                if pp and qq: z+=1
                elif pp: i+=1
                elif qq: j+=1
                else: k+=1
                pos.extend(set(p)); neg.extend(set(q))
                if pp: rptpos.append(p[0])
                if qq: rptneg.append(q[0])
            assert len(pos)==len(set(pos)) and len(neg)==len(set(neg))
            assert z<=1
            assert R==4*k+2*i+2*j+z
            delta=2*m-R
            assert (delta+z)%2==0
            h=(delta+z)//2
            K=len(reps)
            mp=set(A)-set(pos)
            mn=set(A)-set(neg)
            assert len(mp)==h-z-j and len(mn)==h-z-i
            lhs=rptpos+sorted(mn)
            rhs=rptneg+sorted(mp)
            assert len(lhs)==len(rhs)==h
            assert K*t==sum(lhs)-sum(rhs)
            assert 2*K==m-h+i+j+2*z
            if R==2*m-2:
                saturated+=1
                if m%2==0: assert (m//2)*t in D
                else: assert ((m-1)//2)*t in D or ((m+1)//2)*t in D
print(json.dumps({"scope":"exact enumeration of B3 subsets of {0,...,12}; not an infinite proof",
  "B3_sets":sets,"represented_off_difference_shifts":shifts,
  "exactly_saturated_shifts":saturated,
  "identities_checked":["R4(0)","R4(d) for d in D minus {0}","subtraction-free sixth energy",
  "disjoint pair supports","deficit certificate","maximal shift dilation certificate"],
  "all_assertions_passed":True},indent=2))
