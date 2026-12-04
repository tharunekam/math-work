"""Count and certify the one-anchor-column relation as an 8-letter row language."""
from collections import defaultdict
import json

shapes = [(0,0,0)]
for horizontal in (0,2):
    for vertical in (0,2):
        shapes.append(tuple(7 if r==horizontal else 1<<vertical for r in range(3)))
EMPTY=(0,0,0)
NFA=[[[] for _ in range(8)] for _ in range(64)]
TAIL=[[[] for _ in range(8)] for _ in range(64)]
for s in range(64):
    low,high=s%8,s//8
    TAIL[s][low].append(high)
    for a,b,c in shapes:
        if not (low&a or high&b):
            NFA[s][low|a].append((high|b)+8*c)
def edge(state,word,tail):
    mask=0
    for s in range(64):
        if state>>s&1:
            for t in (TAIL if tail else NFA)[s][word]:mask|=1<<t
    return mask
def step(pop,tail=False):
    nxt=defaultdict(int)
    for s,w in pop.items():
        for digit in range(8):
            t=edge(s,digit,tail)
            if t:nxt[t]+=w
    return nxt
front={1:1};states={1};stats=[];transitions=set()
for height in range(1,17):
    for s in front:
        for word in range(8):transitions.add((s,word,False,edge(s,word,False)))
    front=step(front);states.update(front)
    tail=front
    for _ in range(2):
        for s in tail:
            for word in range(8):transitions.add((s,word,True,edge(s,word,True)))
        tail=step(tail,True)
    assert set(tail)=={1}
    stats.append(dict(height=height,distinct_groups=tail[1],front_dfa_sets=len(front),
                      max_nfa_subset=max(s.bit_count() for s in front)))
expected=[5,10,17,40,87,175,372,794,1661,3498,7396,15578,32819,69223,145927,307573]
assert [s['distinct_groups'] for s in stats]==expected
allstates=sorted({0,1}|{s for s,_,_,t in transitions}|{t for s,_,_,t in transitions})
print(json.dumps(dict(orientation_row_masks=shapes,physical_carry_bound=64,
    reachable_nfa_carry_count=len({i for s in states for i in range(64) if s>>i&1}),
    reachable_determinised_subsets=len(allstates),interior_or_flush_edges_requested=len(transitions),
    largest_nfa_subset=max(s.bit_count() for s in allstates),history=stats,
    machine=allstates),indent=2))
