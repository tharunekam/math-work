"""Quantify the slack of the authentic interval Farkas certificates."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import json
from verify_two_active_nonbipartite import words,interleave

def put(table,k,err):
    if err < table.get(k,99999):table[k]=err

def lower_add(dst,source,delta,error):
    for key,value in source.items():put(dst,key+delta,value+error)

def two_rows(word,motif,refined):
    dim=8 if refined else 6
    unit=1<<(8*(dim-1))
    V=[1<<(8*j) for j in range(dim-1)];X=V[:3];P=V[3:5];Q=V[5:7]
    rows={-k:0 for k in V}
    for i in range(3):
        j,k=(i+1)%3,(i-1)%3
        put(rows,2*unit-X[i],0)
        put(rows,X[i]-X[j]-X[k]+(2 if i==2 else 1)*unit,2)
        if i<2:
            put(rows,P[i]-X[i]+unit,1)
            if refined:
                put(rows,X[i]-P[i]-Q[i],2);put(rows,Q[i]-P[i],0);put(rows,unit-Q[i],0)
            else:put(rows,X[i]-2*P[i],2)
    c=[motif.count(str(i)) for i in range(3)]
    put(rows,sum((len(motif)-2-2*z)*x for z,x in zip(c,X))+(c[0]+c[1])*unit,len(motif))
    low=[{X[(i-1)%3]:0} for i in range(3)]
    start={};first=[None,None];ended=set()
    for ch in word:
        if ch.isdigit():
            i=int(ch);gap=(unit if i<2 else 0)
        else:
            tag=ch.upper();i='ABCD'.index(tag)%2;gap=(P if tag in 'AB' else Q)[i]
            if ch.isupper():
                start[tag]=low[i].copy()
                if first[i] is None:first[i]=low[i].copy()
            else:
                lower_add(low[i],start[tag],X[i]-gap,1)
                if refined:
                    if i in ended:lower_add(low[i],first[i],2*X[i]-P[i]-Q[i],2)
                    ended.add(i)
        lower_add(low[(i+1)%3],low[(i-1)%3],gap,1)
    for i in range(3):
        for z,err in low[i].items():put(rows,z-X[i]-X[(i-1)%3],err)
    return rows

def pack(v):return sum(a<<(8*i) for i,a in enumerate(v))

def load_weights(records,dim):
    out=[]
    for c,terms in records:
        assert c>0 and [sum(t[0]*t[i+1] for t in terms) for i in range(dim)]==[0]*(dim-1)+[c]
        weighted={pack(t[1:]):t[0] for t in terms}
        assert len(weighted)==len(terms) and min(weighted.values())>0
        out.append((set(weighted),weighted,c))
    return out

def two(folder):
    cert=json.loads((folder/'two-active-nonbipartite-certificates.json').read_text())
    first=load_weights(cert['first_stage'],6);extra=load_weights(cert['complete_intervals'],8)
    small={};large={};remaining=[];count=0
    def bounds(R,dictionary):
        return [(sum(R[k]*m for k,m in terms.items()),c) for ks,terms,c in dictionary if ks<=R.keys()]
    for motif in ('02102','10210','21021','0120120','1201201','2012012'):
        for w in interleave(motif,words('ABab')):
            stats=bounds(two_rows(w,motif,False),first);count+=1
            if not stats:remaining.append((motif,w));continue
            score=min(F(v,c) for v,c in stats)
            if score not in small:small[score]=(motif,w)
    assert count==8208 and len(remaining)==17
    n=0
    for motif,base in remaining:
        for w in interleave(base,words('CDcd')):
            stats=bounds(two_rows(w,motif,True),extra);assert stats;n+=1
            score=min(F(v,c) for v,c in stats)
            if score not in large:large[score]=(motif,w)
    assert n==72930
    return {'coarse_orders':count,'coarse_exceptions':len(remaining),'fine_orders':n,
        'coarse_maximum_sigma_over_deficit':str(max(small)),'coarse_worst_order':small[max(small)],
        'fine_maximum_sigma_over_deficit':str(max(large)),'fine_worst_order':large[max(large)]}

def three(folder):
    cert=json.loads((folder/'three-active-interval-certificates.json').read_text())['finite']
    X=[1,256,65536];P=[1<<24,1<<32,1<<40];unit=1<<56
    # The finite H coordinate is identically zero in the model. Retain it symbolically
    # in the row keys to verify the literal matrix rows in the original stored order.
    H=1<<48
    outcomes={}
    for w,(c,terms) in cert.items():
        rr={-(1<<(8*i)):0 for i in range(7)}
        for i in range(3):
            j,k=(i+1)%3,(i-1)%3
            put(rr,X[i]-X[j]-X[k]+H+2*unit,2)
            put(rr,X[i]+H-2*P[i],2);put(rr,P[i]-X[i]+unit,1)
        low=[{X[(i-1)%3]:0} for i in range(3)];start={}
        for ch in w:
            i='ABC'.index(ch.upper())
            if ch.isupper():start[i]=low[i].copy()
            else:lower_add(low[i],start[i],X[i]+H-P[i],1)
            lower_add(low[(i+1)%3],low[(i-1)%3],P[i],1)
        for i in range(3):
            for z,err in low[i].items():put(rr,z-X[i]-X[(i-1)%3]-H,err)
        for z,err in list(rr.items()):put(rr,2*z,2*err)
        assert [sum(t[0]*t[j+1] for t in terms) for j in range(8)]==[0]*7+[c]
        outcomes[w]=F(sum(t[0]*rr[pack(t[1:])] for t in terms),c)
    assert len(outcomes)==90
    mx=max(outcomes.values())
    return {'orders':len(outcomes),'maximum_sigma_over_deficit':str(mx),
        'worst_order':min(w for w,value in outcomes.items() if value==mx)}

if __name__=='__main__':
    p=Path(__file__).resolve().parent
    print(json.dumps({'three_active':three(p),'two_active_odd_core':two(p)},indent=2,sort_keys=True))
