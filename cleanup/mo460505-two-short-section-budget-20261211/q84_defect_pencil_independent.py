from itertools import product, combinations
from collections import defaultdict

points=[x for x in product(range(3),repeat=3) if next((a for a in x if a),0)==1]
P=set(points)
# Generate lines as spans, not hyperplane kernels.
def norm(x):
    a=next(z for z in x if z)
    return tuple(a*z%3 for z in x)
lines={frozenset((a,b,norm(tuple((x+y)%3 for x,y in zip(a,b))),norm(tuple((x-y)%3 for x,y in zip(a,b))))) for a,b in combinations(points,2)}
def moment(S):
    return tuple(sum(x[i]*x[j] for x in S)%3 for i in range(3) for j in range(i,3))
def missing(S):
    matches=[L-S for L in lines if S<=L]
    return matches[0] if matches else None
buckets=defaultdict(list)
for S in combinations(points,3):
    buckets[moment(S)].append(frozenset(S))
pairs=0
for bucket in buckets.values():
    for A,B in combinations(bucket,2):
        if A&B: continue
        pairs+=1
        assert missing(A) is not None and missing(A)==missing(B)
p=(1,0,0)
expected={A|B for A,B in combinations([L-{p} for L in lines if p in L],2)}
actual={frozenset(S) for S in combinations(points,6) if moment(S)==moment([p])}
assert actual==expected and len(actual)==6
assert len(points)==len(lines)==13 and pairs==78
print(dict(points=len(P),lines=len(lines),triples=sum(map(len,buckets.values())),disjointEqual=pairs,sixSets=1716,validSixSets=len(actual)))
