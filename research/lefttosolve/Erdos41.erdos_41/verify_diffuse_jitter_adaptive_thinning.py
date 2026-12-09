"""Exact finite audit of occupancy and collision-support steps; not an audit of literature asymptotics."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


def subsets(s):
    for k in range(len(s)+1):
        yield from combinations(s,k)


def b3(s):
    sums=[sum(t) for t in combinations_with_replacement(s,3)]
    return len(sums)==len(set(sums))


def supports(s):
    sums=defaultdict(list)
    edges=set()
    for t in combinations_with_replacement(s,3):
        for u in sums[sum(t)]:
            a,b=Counter(t),Counter(u)
            edge=frozenset((a-b).keys()|(b-a).keys())
            assert 3<=len(edge)<=6
            edges.add(edge)
        sums[sum(t)].append(t)
    return edges

# Non-identically distributed and genuinely history-dependent transition law.
# Both the support and probabilities depend on the last outcome. Test the
# deterministic envelope b_i(x) = max over histories of the conditional PMF.
m=5
states={():F(1)}
envelopes=[]
for i in range(m):
    nxt=defaultdict(F); env=defaultdict(F)
    for history, prob in states.items():
        x=(history[-1] if history else 0)
        law=Counter([i-1, (x+i)%5, (2*x+1)%6, i+2])
        for y,c in law.items():
            py=F(c,4)
            nxt[history+(y,)]+=prob*py
            env[y]=max(env[y],py)
    states=nxt; envelopes.append(env)
assert sum(states.values())==1
universe=tuple(sorted(set().union(*[set(h) for h in states])))
occupancy_checks=0; nontrivial=0
for target in subsets(universe):
    actual=sum(prob for h,prob in states.items() if set(target)<=set(h))
    bound=F(1)
    for x in target:
        bound*=sum(env.get(x,0) for env in envelopes)
    assert actual<=bound
    nontrivial+=0<actual<bound<1
    occupancy_checks+=1

# Verify fixed-target occupancy under independent nonuniform supports, with
# a nonvacuous small column envelope and positive target hits.
laws=[{4*i:F(1,2),4*i+1:F(1,3),4*i+2:F(1,6)} for i in range(4)]
realizations=[]
for h in product(*[tuple(law) for law in laws]):
    prob=F(1)
    for i,x in enumerate(h): prob*=laws[i][x]
    realizations.append((h,prob))
for target in subsets(tuple(sorted(set().union(*[set(law) for law in laws])))):
    actual=sum(prob for h,prob in realizations if set(target)<=set(h))
    bound=F(1)
    for x in target: bound*=sum(law.get(x,0) for law in laws)
    assert actual<=bound
    nontrivial+=0<actual<1 and bound<1
    occupancy_checks+=1
assert nontrivial>0

# Every subset of an arbitrary finite donor is B3 exactly when it avoids
# all primitive collision supports. Test nonvacuous repeated-role edges.
collision_checks=0; edge_sizes=Counter(); deletion_checks=0
for donor in [(0,1,2,3,4,5,6,7),(0,1,4,10,12,17,20,25),(1,2,4,8,16,32,64,128),tuple(range(1,11))]:
    edges=supports(donor); edge_sizes.update(map(len,edges))
    alpha=0
    for t in subsets(donor):
        assert b3(t)==(not any(e<=set(t) for e in edges))
        if b3(t): alpha=max(alpha,len(t))
        collision_checks+=1
    for p in [F(1,4),F(1,2),F(3,4),F(1)]:
        expected=F(0)
        for t in subsets(donor):
            keep=set(t)
            for edge in sorted(edges,key=lambda x:(len(x),tuple(sorted(x)))):
                if edge<=keep: keep.remove(min(edge))
            assert b3(keep)
            prob=p**len(t)*(1-p)**(len(donor)-len(t))
            expected+=prob*len(keep)
        assert alpha>=expected>=p*len(donor)-len(edges)*p**3
        deletion_checks+=1
    if 2*alpha<=len(donor):
        assert len(edges)*8*alpha**2>=len(donor)**3
assert edge_sizes[3] and edge_sizes[6]
print('occupancy checks:',occupancy_checks,'positive nonvacuous cases:',nontrivial)
print('support avoidance checks:',collision_checks,'support sizes:',dict(sorted(edge_sizes.items())))
print('exact deletion expectation checks:',deletion_checks)
