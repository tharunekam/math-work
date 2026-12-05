#!/usr/bin/env python3
"""Independent integer checks; no numerical tolerance and no Lean claim."""
from collections import Counter
from itertools import combinations

edges = list(combinations(range(8), 2))
four = list(combinations(range(8), 4))
compat = [sum(1 << j for j, (c, d) in enumerate(edges)
              if len({a,b,c,d}) < 4 or ((a<c<b) != (a<d<b)))
          for a,b in edges]
ind = [sum(1 << j for j,e in enumerate(edges) if set(e)<=set(s)) for s in four]
hist = Counter()
min_ind = len(four)

def search(g, avail, k):
    global min_ind
    hist[k] += 1
    min_ind = min(min_ind, sum(not (g & m) for m in ind))
    while avail:
        bit = avail & -avail
        avail ^= bit
        j = bit.bit_length()-1
        search(g|bit, avail&compat[j], k+1)

search(0, (1<<len(edges))-1, 0)
assert [hist[i] for i in range(9)] == [1,28,238,924,1961,2440,1784,712,120]
assert max(hist)==8 and sum(hist.values())==8208 and min_ind==4
print("compatible chord families:", sorted(hist.items()), "min independent fours:", min_ind)

P = [(-2,0),(-1,-3),(-1,3),(3,-3),(3,3),(4,0)]
def numerator(i,j):
    a,b=P[i]; c,d=P[j]
    return 3*(a-c)**2+(b-d)**2
for k in (3,4):
    cliques=[s for s in combinations(range(6),k)
             if all(numerator(i,j)<=48 for i,j in combinations(s,2))]
    assert cliques==([(0,1,2),(3,4,5)] if k==3 else [])
    print("rhombus cliques", k, cliques)

def Q(a,b): return a*a+a*b+b*b
H={(a,b) for a in range(-3,4) for b in range(-3,4) if Q(a,b) in (0,1,3)}
assert len(H)==13
E1=H|{(-2,0),(-2,2),(0,-2)}
E2=H|{(-2,0),(0,2),(2,-2)}
F=(H-{(-1,-1),(-2,1)})|{(2,0),(0,2),(-2,2),(2,1)}
def spectrum(S):
    return Counter(Q(a-c,b-d) for (a,b),(c,d) in combinations(S,2))
for name,S,expected in (("E1",E1,[33,24,20,24,9,4,6]),
                        ("E2",E2,[33,24,18,24,9,6,6]),
                        ("F15",F,[30,21,18,21,6,3,6])):
    counts=spectrum(S)
    assert sorted(counts)==[1,3,4,7,9,12,13]
    assert [counts[q] for q in sorted(counts)]==expected
    print(name,len(S),sorted(counts.items()))
    if len(S)==16:
        for p in S:
            c=spectrum(S-{p})
            assert c[1]>=27 and all(0<c[q]<=15 for q in (9,12,13))
        print("all",len(S),"deletions checked")
