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


X=faces([(0,1,3),(0,2,3),(1,2,3),(2,4,5,6)])
Q={frozenset(0 if v==1 else v for v in s) for s in X}
C={s for s in X if not s & {0,1} and s|{0} in X and s|{1} in X}
E={s for s in C if s|{0,1} in X}
assert C!=E and C-E=={frozenset({2}),frozenset({2,3})}
assert all(len(s)<3 for s in C)
assert collapse(C)==[[[2],[2,3]]]
Q1=faces([(2,)+s for s in it.combinations([0,3,4,5,6],3)])
assert Q<=Q1
Y=set()
for s in Q1:
    Y.add(s)
    if 0 in s and len(s)<=3:
        Y.add((s-{0})|{1})
        Y.add(s|{1})
assert X<=Y and faces(Y)==Y
assert all(frozenset(s) in Y for s in it.combinations(range(7),3))
assert max(map(len,Y))==4
assert {frozenset(0 if v==1 else v for v in s) for s in Y}==Q1
out={name:{'f_vector':[sum(len(s)==k for s in K) for k in range(1,5)],
           'collapse_pairs':collapse(K)} for name,K in [('X',X),('Q',Q),('Q1',Q1),('Y',Y)]}
out['defect']={'common':[sorted(s) for s in sorted(C,key=lambda s:(len(s),tuple(sorted(s))))],
               'edge':[sorted(s) for s in sorted(E,key=lambda s:(len(s),tuple(sorted(s))))],
               'relative_unit_boundary':1}
print(json.dumps(out,sort_keys=True,separators=(',',':')))
