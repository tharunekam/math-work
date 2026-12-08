import itertools as it
import json


def faces(facets):
    return {frozenset(t) for f in facets for k in range(len(f)+1)
            for t in it.combinations(f,k)}


def collapse(K):
    K=set(K)
    pairs=[]
    while len(K)>2:
        for a in sorted(K,key=lambda s:(-len(s),tuple(sorted(s)))):
            if not a:
                continue
            supers=[b for b in K if a < b]
            if len(supers)==1 and len(supers[0])==len(a)+1:
                b=supers[0]
                K.remove(a)
                K.remove(b)
                pairs.append([sorted(a),sorted(b)])
                break
        else:
            raise AssertionError('collapse stalled')
    assert len(K)==2 and frozenset() in K
    return pairs


def links(K):
    C={s for s in K if not s & {0,1} and s|{0} in K and s|{1} in K}
    E={s for s in C if s|{0,1} in K}
    return C,E


def quotient(K):
    return {frozenset(0 if v==1 else v for v in s) for s in K}


X=faces([(0,2,3,4),(1,2,3,4),(0,1,2,3),(0,1,2,4),(2,4,5,6)])
Q=quotient(X)
C,E=links(X)
S=frozenset({2,3,4})
R=frozenset({3,4})
assert C-E=={S,R}
assert R==S-{2}  # boundary coefficient +1 in increasing orientation
Q1=faces([(2,)+s for s in it.combinations([0,3,4,5,6],3)])
assert Q<=Q1
Y=set()
for s in Q1:
    Y.add(s)
    if 0 in s:
        if len(s)<=3 or s-{0}==S:
            Y.add((s-{0})|{1})
        if len(s)<=3 and s-{0}!=R:
            Y.add(s|{1})
assert X<=Y and faces(Y)==Y
assert all(frozenset(s) in Y for s in it.combinations(range(7),3))
assert max(map(len,Y))==4
assert quotient(Y)==Q1
C1,E1=links(Y)
assert C1-E1=={S,R}
out={name:{'f_vector':[sum(len(s)==k for s in K) for k in range(1,5)],
           'collapse_pairs':collapse(K)} for name,K in [('X',X),('Q',Q),('Q1',Q1),('Y',Y)]}
out['relative_minor']={'row':sorted(R),'column':sorted(S),'determinant':1}
print(json.dumps(out,sort_keys=True,separators=(',',':')))
