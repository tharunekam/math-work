"""Exact checks of the sliding-interval estimate on Andrasfai blow-ups."""
from fractions import Fraction as F
from itertools import product
import json

def check(capacity, i, s):
    n=len(capacity)
    w=[F(x,sum(capacity)) for x in capacity]
    masses=[sum(w[(j+h)%n] for h in range(i)) for j in range(n)]
    a=min(masses)
    if not a<=s<=2*a:
        return False
    j=masses.index(a);u=max(w);L=s-a
    left=[w[(j+h)%n] for h in range(i)]
    right=[w[(j+i+h)%n] for h in range(i)]
    y=[];remaining=L
    for room in right:
        q=min(room,remaining);y.append(q);remaining-=q
    assert remaining==0
    literal=sum(y[h]*sum(left[:h+1]) for h in range(i))
    selection=[F(0)]*n
    for k in range(i):
        selection[(j+k)%n]=left[k];selection[(j+i+k)%n]=y[k]
    edges=sum(selection[v]*selection[t] for v in range(n) for t in range(v+1,n) if i<=t-v<=2*i-1)
    assert edges==literal and sum(selection)==s and all(x<=t for x,t in zip(selection,w))
    assert all(sum(left[:h])<=sum(right[:h]) for h in range(i+1))
    assert literal<=F(1,2)*(L+u/2)**2
    return True

def main():
    tested=0
    for i in range(2,6):
        n=3*i-1
        for a,b,c,e in product(range(1,5),range(4),range(3),range(2)):
            w=[a+(b if (j*j+3*j)%7<3 else 0)+(c if j%3==0 else 0)+(e if j in (0,2*i-1) else 0) for j in range(n)]
            for s in (F(2,5),F(9,20),F(1,2),F(11,20)):
                tested+=check(w,i,s)
    # On the corresponding atomless circle, a mass-s interval has cost (s-1/3)^2/2.
    # The finite uniform formula converges to that value when 1/3 <= s <= 2/3.
    print(json.dumps(dict(exact_weight_and_mass_checks=tested,indices=[2,3,4,5]),sort_keys=True))

if __name__=='__main__':
    main()
