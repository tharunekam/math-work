"""Nested residue profiles and regular-hexagon branches of W≤36, n=10 and six distances."""
from itertools import combinations
from math import comb
from fractions import Fraction as F
from collections import Counter
import json
from nine_hex_components import MID,HEX,H,palette,roots,valid,distance,vthree,witness

def h(n,k):
    q,r=divmod(n,k)
    return k*q*(q-1)//2+r*q
def profiles():
    found=[]
    for a in range(4,10):
        for b in range(1,a+1):
            c=10-a-b
            if c<0 or c>b:continue
            for e in range({4:2,5:3,6:3,7:5,8:5,9:5}[a],6):
                o=6-e
                W=sum(t*(h(t-1,e)+h(10-t,o)) for t in (a,b,c) if t)
                if W<=36:found.append({'classes':[a,b,c],'e':e,'o':o,'Wmin':W})
    return found
def sweep(seed,Bn,Cn):
    old=palette(seed)
    pars=sorted({r for a in old for t in palette(MID) for r in roots(F(a,t)) if r>0})
    counts=Counter();hits=[]
    for r in pars:
        U=[(r*x,r*y) for x,y in MID]
        for bi in combinations(range(6),Bn):
            B=[U[i] for i in bi]
            if not palette(B)<=old:continue
            for ci in combinations([i for i in range(6) if i not in bi],Cn):
                C=[U[i] for i in ci];parts=[seed,B,C]
                if not palette(C)<=old:continue
                P=seed+B+C
                if not valid(P):continue
                counts['valid_and_internal']+=1
                outer={distance(p,q) for X,Y in combinations(parts,2) for p in X for q in Y}
                if len(outer)>3 or outer&old:continue
                counts['cross_palette']+=1
                if max(map(vthree,outer))>=min(map(vthree,old)):continue
                counts['valuations']+=1
                W=witness(P)
                if W<=36:hits.append([str(r),bi,ci,W])
    return {'classes':[len(seed),Bn,Cn],'scales':list(map(str,pars)),'counts':dict(counts),'W_le_36':hits}
if __name__=='__main__':
    print(json.dumps({'profiles':profiles(),'hex_cases':[sweep(H,5,0),sweep(H,4,1),sweep(HEX,4,0)]},sort_keys=True))
