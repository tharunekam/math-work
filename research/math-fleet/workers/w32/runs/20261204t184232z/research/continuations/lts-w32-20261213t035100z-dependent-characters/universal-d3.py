"""Finite exact obstruction certificate for three dependent unit characters.
No sampled angles. Every distinct attained Laurent pair is classified.
"""
from itertools import product, combinations
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
import json

D=3
S=list(product((0,1),repeat=D))
E=list(product((-1,0,1),repeat=D))
J=[tuple(i for i,x in enumerate(e) if x) for e in E]
subsets=sorted(set(J))
keys=[(j,k) for j in subsets for size in range(0,len(j)+1,2) for k in combinations(j,size)]
pairs=list(combinations(range(D),2))
index={e:i for i,e in enumerate(E)}
shifts=[[index[tuple(x-y for x,y in zip(s,t))] for t in S] for s in S]

def clouds(kind):
    A=[];B=[]
    if kind=='cube':
        for v in product((0,1),repeat=len(S)):(B if sum(v)%2 else A).append(v)
    else:
        alphabet=[(1,0),(0,1),(1,1)]+([(1,-1)] if kind=='signed' else [])
        for fs in product(alphabet,repeat=D):
            v=tuple(prod(f[b] for f,b in zip(fs,s)) for s in S)
            (B if sum(a!=0 and b!=0 for a,b in fs)%2 else A).append(v)
        if kind=='face':A.pop(0)
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    return A,B

def autocorrelation(a,b):
    c=[0]*len(E);v=[x-y for x,y in zip(a,b)]
    for s,x in enumerate(v):
        for t,y in enumerate(v): c[shifts[s][t]]+=x*y
    return tuple(c)

def walsh(h):
    return { (j,k):(-1)**(len(k)//2)*sum(h[i]*prod(E[i][r] for r in k) for i,t in enumerate(J) if t==j) for j,k in keys }

def classify(a,b):
    h={k:a[k]-b[k] for k in keys}
    if any(h[j,()] for j in subsets if len(j)<=1):return 'constant_or_singleton'
    eq={}
    for j in pairs:
        c0,c1=h[j,()],h[j,j]
        if c0==c1==0:continue
        if c1==0:return 'nonzero_pair_constant'
        t=Fraction(-c0,c1)
        if t<=0:return 'nonpositive_slope_product'
        if t==1:return 'reciprocal_slopes_same_squareclass'
        eq[j]=t
    j=tuple(range(D));c0=h[j,()];cs=[h[j,k] for k in pairs]
    # Substitute forced slope products into the triple-support linear form.
    c0=Fraction(c0)+sum(c*eq[k] for c,k in zip(cs,pairs) if k in eq)
    free=[c for c,k in zip(cs,pairs) if k not in eq and c]
    if not free:
        assert c0!=0,(h,eq)
        return 'nonzero_triple_constant'
    # In the tested exact families the remaining equations have no constant term.
    assert not eq and c0==0,(h,eq,c0,free)
    if len(free)==1:return 'single_nonzero_triple_term'
    assert len(free)==2 and abs(free[0])==abs(free[1]),(h,free)
    return 'same_sign_triple_terms' if free[0]*free[1]>0 else 'equal_slopes_same_squareclass'

def main():
    out=[]
    for kind in ['cube','face','signed']:
        A,B=clouds(kind);labels=sorted({autocorrelation(a,b) for a in A for b in B});ws=list(map(walsh,labels))
        assert len({tuple(w[k] for k in keys) for w in ws})==len(labels)
        counts=Counter(classify(a,b) for a,b in combinations(ws,2))
        assert sum(counts.values())==len(labels)*(len(labels)-1)//2
        out.append(dict(kind=kind,n=len(A),edges=len(A)*len(B),formal=len(labels),pair_classes=dict(sorted(counts.items()))))
    print(json.dumps(out,indent=2))

if __name__=='__main__': main()
