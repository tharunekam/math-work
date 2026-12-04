from fractions import Fraction
from itertools import combinations, permutations
from math import comb, perm
from collections import Counter
cases=0
for m in range(2,8):
    for n in range(2,m+1):
        for k in range(2,n+1):
            probs=Counter()
            r=k-1
            weight=Fraction(1,comb(n-1,r)*perm(m,r))
            for cols in combinations(range(1,n),r):
                for rows in permutations(range(m),r):
                    for j,i in zip(cols,rows): probs[i,j]+=weight
                    unused=set(range(m))-set(rows)
                    if 0 in unused: probs[0,0]+=weight
                    else:
                        for i in unused: probs[i,0]+=weight/len(unused)
            p=Fraction(r,m*(n-1))
            assert all(probs[i,j]==p for i in range(m) for j in range(1,n))
            assert all(probs[i,0]==Fraction(r,m*(m-1))<=p for i in range(1,m))
            assert sum(probs.values())==k
            cases+=1
print(f'Exact marginal enumeration passed in {cases} triples, 2 ≤ k ≤ n ≤ m ≤ 7.')
