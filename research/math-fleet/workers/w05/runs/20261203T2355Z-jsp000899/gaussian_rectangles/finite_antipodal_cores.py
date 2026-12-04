"""Exact possible additions to antipodal subsets of regular 10-,12-,14-gons.

Trace basis generator X=2cos(pi/(2q)). The specified polynomials can be
verified by Z^degree f(Z+1/Z)=Phi_(4q)(Z).
"""
from functools import lru_cache
from itertools import combinations, permutations
from collections import Counter
import json


POLYNOMIALS={5:(5,0,-5,0,1),6:(1,0,-4,0,1),7:(-7,0,14,0,-7,0,1)}


def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))


def test(q):
    f=POLYNOMIALS[q]; degree=len(f)-1
    one=(1,)+(0,)*(degree-1); zero=sub(one,one); twice=add(one,one)
    X=(0,1)+(0,)*(degree-2)
    @lru_cache(None)
    def mul(a,b):
        v=[0]*(2*degree-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                v[i+j]+=x*y
        for n in reversed(range(degree,len(v))):
            for j in range(degree):
                v[n-degree+j]-=v[n]*f[j]
        return tuple(v[:degree])
    T=[twice,X]
    for _ in range(4*q-2):T.append(sub(mul(X,T[-1]),T[-2]))
    assert T[-1]==X and T[2*q]==sub(zero,twice)
    chord=tuple(sub(twice,T[2*i]) for i in range(1,q+1))
    assert len(set(chord))==q
    @lru_cache(None)
    def candidate(axis_parity):
        # Enumerate every ratio r with at least two distinct old matches,
        # independent of which antipodal subset of the regular polygon occurs.
        projections=sorted({T[(2*i-axis_parity)%(4*q)] for i in range(2*q)})
        found=[]
        checked=0
        for u,v in combinations(projections,2):
            d=sub(v,u);d2=mul(d,d)
            for a,b in permutations(chord,2):
                n=sub(a,b);n2=mul(n,n);nd=mul(n,d)
                checked+=1
                if n==zero or n2==d2:continue
                if add(d2,n2)!=add(mul(d2,a),mul(nd,u)):continue
                if any(mul(n,dd)==mul(nn,d) for nn,dd in found):continue
                found.append((n,d))
        return checked,tuple(found)
    rows=[]
    for m in range(4,q+1):
        feasible=[]; tested=0;n3_axes=0
        for lines in combinations(range(q),m):
            indices=lines+tuple(i+q for i in lines)
            old={sub(twice,T[(2*i-2*j)%(4*q)]) for i,j in combinations(indices,2)}
            assert set(chord)==old
            if m-(7-len(old))<2:continue
            for axis in range(2*q):
                # On a line carrying a pair of old antipodes, a new site
                # creates a collinear triple. The zero site does so as well.
                if axis%2==0 and (axis//2)%q in lines:continue
                n3_axes+=1
                projections={T[(2*i-axis)%(4*q)] for i in indices}
                assert len(projections)>=m
                for n,d in candidate(axis%2)[1]:
                    tested+=1
                    d2=mul(d,d); n2=mul(n,n); nd=mul(n,d)
                    old_scaled={mul(d2,a) for a in old}
                    actual={sub(add(d2,n2),mul(nd,u)) for u in projections}
                    if len(actual|old_scaled)<=7:
                        feasible.append({'hull':lines,'axis':axis,'r_n':n,'r_d':d,'pinned':len(actual),'all':len(actual|old_scaled)})
        rows.append({'q':q,'m':m,'n3_axes':n3_axes,'tested':tested,'feasible':feasible})
    return {'q':q,'radius_ratios_enumerated_per_axis_parity':[candidate(k)[0] for k in range(2)],
            'distinct_radii_after_one_match_and_filter_r_squared_1':[len(candidate(k)[1]) for k in range(2)],'outer_sizes':rows}


if __name__=='__main__':
    for q in POLYNOMIALS:print(json.dumps(test(q),sort_keys=True))
