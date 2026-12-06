# N52 original 86-hole seed; all rotations and coordinates are unrestricted.
# Each pair must realize at least one order whose seed gap is >= min(-28,max_gap).
# Verify 27 forced orders, then a contradiction, using only lower lengths n.
from itertools import combinations
P=[tuple(map(int,l.split())) for l in '''1 43 72 1 2
4 77 29 4 5
7 81 29 7 8
11 113 61 11 12
12 87 44 13 12
16 88 29 17 16
22 44 71 23 22
25 43 93 26 25
26 124 47 26 27
27 42 118 27 28
28 77 0 28 29
31 0 40 32 31
34 32 37 35 34
36 41 0 36 37
37 113 74 37 38
40 0 0 41 40
41 0 113 42 41
42 0 71 43 42
43 0 154 43 44
44 69 101 44 45
45 67 56 46 45
46 105 0 46 47
47 151 0 47 48
48 150 48 48 49
49 149 97 49 50
50 96 147 50 51
51 146 147 52 51
52 43 146 53 52
10 100 46 11 10
13 111 47 13 14
19 67 37 20 19
35 113 112 36 35'''.splitlines()]
N={r[0]:r for r in P}; labels=list(N); E=[set(),set()]; C={}
assert len(N)==32 and sum(r[3]*r[4] for r in P)==198**2
for i,j in combinations(labels,2):
    g={(a,u,v):N[v][1+a]-N[u][1+a]-N[u][3+a] for a in range(2) for u,v in [(i,j),(j,i)]}
    opts={e for e,v in g.items() if v>=min(-28,max(g.values()))}; C[frozenset([i,j])]=opts
    if len(opts)==1:
        a,u,v=next(iter(opts)); E[a].add((u,v))
assert list(map(len,E))==[30,28]
def impossible(a,u,v):
    edges=E[a]|{(u,v)}; memo={}; active=set()
    def longest(i):
        if i in active:raise ValueError('cycle')
        if i not in memo:
            active.add(i); memo[i]=i+max([longest(j) for k,j in edges if k==i]+[0]); active.remove(i)
        return memo[i]
    try:return max(longest(i) for i in labels)>198
    except ValueError:return True
forced=[(1,36,27),(1,27,52),(1,28,50),(0,31,46),(0,31,48),(1,36,34),(0,34,48),(1,34,52),(1,36,42),(1,36,44),(0,37,48),(0,41,50),(0,41,52),(0,42,49),(1,44,52),(0,31,45),(0,34,45),(0,42,44),(1,46,45),(0,27,44),(1,34,27),(0,45,37),(1,34,22),(0,42,22),(1,22,27),(1,40,34),(1,34,41)]
for a,u,v in forced:
    opts=C[frozenset([u,v])]; assert (a,u,v) in opts
    assert all(impossible(*e) for e in opts-{(a,u,v)})
    E[a].add((u,v))
assert C[frozenset([34,42])]=={(0,42,34),(1,34,42)}
assert all(impossible(*e) for e in C[frozenset([34,42])])
assert list(map(len,E))==[43,42]
print('UNSAT: 58 initial orders, 27 forced orders, final pair 34/42; turns unrestricted')
