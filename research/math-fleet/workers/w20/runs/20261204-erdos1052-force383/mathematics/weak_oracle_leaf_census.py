"""Replay exact existing leaf states under conservative low-cost compositeness oracles.

The pure exponent obligations still use the previously validated proper-factor table
for Mersenne inputs. The nonpure oracle can discard checks without invalidating a
bound; per-node opcodes explicitly select the cheapest candidate that closes.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json, sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'certificate'))
from generate_linear_plan import LinearTree, ROOTS
from singleton_half_search import ratio
from audit_linear_caps import S, cd, pure, bound_product
import generate_subtrees as g
rows=[(),(3,),(3,5,7),(3,5,7,11,13,17,19,23,29,31)]
@lru_cache(None)
def comp(n,which):
    if ((n+1)&n)==0: return g.composite(n)
    return any(q<n and n%q==0 for q in rows[which])
@lru_cache(None)
def weakprice(q,N,which):
    a=1
    while a<=100:
        r=q*(2**a)-1
        if r>=N and (r>=2**50 or not comp(r,which)): break
        a+=1
    r=q*2**a-1;k=1
    while k<=40 and 2*k*r-1<2**50 and comp(2*k*r-1,which):k+=1
    f=2*k*r-1
    return cd(S*(r+1)*(f+1),r*(f-1))
def run(label):
    tree=LinearTree(label);stats=Counter();plans=[bytearray(tree.code) for _ in rows]
    for i,st in tree.states.items():
        if tree.code[i]!=0:continue
        qs,v,N=st;m=min(qs,default=1);nu,de=ratio(st);cap=pure(N)
        stats['leaves']+=1
        for j in range(len(rows)):
            ws=[max(weakprice(q,N,j),S+cd(S,max(N,2*q*m-1)-1)) for q in qs]
            passes=cd(bound_product(ws)*cap,S)*de<S*nu
            stats[f'weak{j}_closed']+=passes
            if not passes: plans[j][i]=1
    return {'root':label,**stats}
if __name__=='__main__':
    results=[run(k) for k in ROOTS]
    data={'status':'Python replay only; weaker oracles still need to be tested by Lean','trials':rows,'results':results}
    (HERE/'weak-oracle-leaf-census.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data),flush=True)
