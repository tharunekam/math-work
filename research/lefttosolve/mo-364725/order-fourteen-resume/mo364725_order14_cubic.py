"""Exhaustive connected cubic 14x14 incidence subgraphs on seven labels.
Use complements for chambers; both sides are triples and edges are disjointness.
Fix one row and its unique absent neighbor by symmetry. All assignments use exact integers.
"""
from itertools import combinations
from collections import Counter
from hashlib import sha256
import json
T=list(combinations(range(7),3)); M=[sum(1<<x for x in t) for t in T]
N=[sum(1<<j for j,b in enumerate(M) if not a&b) for a in M]
assert all(x.bit_count()==4 for x in N)
CAP=14
nodes=0; leaves=Counter(); determinants=Counter(); examples={}
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b

def det(A):
    a=[list(r) for r in A]; n=len(a); d=1; sign=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if a[i][k]),None)
        if i is None:return 0
        if i!=k:a[i],a[k]=a[k],a[i];sign=-sign
        p=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r=divmod(p*a[i][j]-a[i][k]*a[k][j],d);assert r==0;a[i][j]=q
            a[i][k]=0
        d=p
    return sign*a[-1][-1]
def signed(i,j):
    if M[i]&M[j]:return 0
    c=127^M[j]; x=(c^M[i]).bit_length()-1
    return (-1)**((c&((1<<x)-1)).bit_count())
def search(p,q,u,v):
    global nodes
    nodes+=1
    # p,q are selected row/column masks; u,v forbidden masks.
    while True:
        if p&u or q&v or p.bit_count()>CAP or q.bit_count()>CAP:return
        old=(p,q,u,v); choice=None
        for side,(a,b,z) in enumerate(((p,q,v),(q,p,u))):
            for i in bits(a):
                nb=N[i]; have=(nb&b).bit_count(); no=(nb&z).bit_count()
                if have>3 or no>1:return
                if no==1:
                    if side:p|=nb&~z
                    else:q|=nb&~z
                elif have==3:
                    if side:u|=nb&~b
                    else:v|=nb&~b
                else:
                    opts=nb&~b
                    if choice is None or opts.bit_count()<choice[0]:choice=(opts.bit_count(),side,nb,opts)
        if old==(p,q,u,v):break
    if choice is None:
        assert p.bit_count()==q.bit_count()
        assert all((N[i]&q).bit_count()==3 for i in bits(p))
        assert all((N[j]&p).bit_count()==3 for j in bits(q))
        leaves[p.bit_count()]+=1
        if p.bit_count()==CAP:
            D=abs(det([[signed(i,j) for j in bits(q)] for i in bits(p)]))
            determinants[D]+=1;examples.setdefault(D,[list(bits(p)),list(bits(q))])
        return
    _,side,nb,opts=choice
    for i in bits(opts):
        b=1<<i
        if side:search(p|(nb^b),q,u|b,v)
        else:search(p,q|(nb^b),u,v|b)
if __name__=='__main__':
    missing=N[0]&-N[0]
    search(1,N[0]^missing,0,missing)
    print(json.dumps(dict(nodes=nodes,leaves=dict(leaves),determinants=dict(determinants),examples=examples),sort_keys=True))
