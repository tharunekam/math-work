"""Exact possible antipodal inner pairs for a full regular octagon at budget 7."""
from itertools import combinations,permutations,product
import json


# Real cyclotomic generator X=2cos(pi/8), X^4-4X^2+2=0.
Z=(0,0,0,0);O=(1,0,0,0);X=(0,1,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,m):return tuple(x*m for x in a)
def mul(a,b):
    v=[0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    for k in (6,5,4):v[k-4]-=2*v[k];v[k-2]+=4*v[k]
    return tuple(v[:4])


def main():
    T=[scale(O,2),X]
    for _ in range(14):T.append(sub(mul(X,T[-1]),T[-2]))
    A={sub(T[0],T[j]) for j in (2,4,6,8)}
    values={T[j] for j in (1,3,5,7)}
    candidates=[];tested=0;out=[]
    for a,t in product(A,values):
        # From C_t(r)=a and another old-chord match.
        cases=[(sub(a,b),sub(u,t)) for b,u in product(A,values) if b!=a and u!=t]
        # From 4r²=b old, or 4r²=C_u(r).
        cases.extend((sub(add(scale(O,4),b),scale(a,4)),scale(t,4)) for b in A)
        cases.extend((sub(scale(O,4),scale(a,3)),add(scale(t,3),u)) for u in values)
        for n,d in cases:
            tested+=1
            assert d!=Z
            if n==Z:continue
            dd=mul(d,d);nn=mul(n,n);nd=mul(n,d)
            if nn==dd or sub(add(dd,nn),mul(nd,t))!=mul(dd,a):continue
            if any(mul(n,v)==mul(u,d) for u,v in candidates):continue
            candidates.append((n,d))
            old={mul(dd,b) for b in A}
            pinned={sub(add(dd,nn),mul(nd,u)) for u in values}
            all_lengths=old|pinned|{scale(nn,4)}
            if len(all_lengths)<=7:
                out.append({'n':n,'d':d,'colors':len(all_lengths)})
    print(json.dumps({'tested_ratio_formulas':tested,'candidates_with_match':len(candidates),
                      'remaining':out},sort_keys=True))


if __name__=='__main__':main()
