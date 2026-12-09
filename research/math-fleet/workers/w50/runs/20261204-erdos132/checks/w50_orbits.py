from w50_hensel import *
from itertools import permutations, combinations
from collections import defaultdict
leaves=[tuple(map(int,l.split()[4:])) for l in open('/tmp/w50cap.out') if l.startswith('leaf ')]
def canon(p):
 return min(tuple(sorted(M[A[z][N[a]]][I[A[b][N[a]]]] for z in p)) for a,b in permutations(p,2))
def hist(p):return sorted(Counter(M[A[x][N[y]]][A[C[x]][N[C[y]]]] for x,y in combinations(p,2)).values())
orb=defaultdict(list)
for p in leaves:orb[canon(p)].append(p)
print('affine orbits',len(orb))
for p,v in sorted(orb.items()):print(p,'count',len(v),'hist',hist(p))
for p,v in orb.items():
 assert len({canon(tuple(sorted(M[z][z] if False else M[M[z][z]][z] for z in q))) for q in v})==1
