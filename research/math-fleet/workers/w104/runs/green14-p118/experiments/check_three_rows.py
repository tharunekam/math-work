"""Exhaustively check every coloring of small boards against the compatible-triple rule."""
import itertools
import json
from pathlib import Path
import random
import sys
rng=random.Random(202612051704)
n=8
full=(1<<n)-1
bit=lambda p:1<<p
def points(x):
    return [i for i in range(n) if x&bit(i)]
triples=[[0]*n for _ in range(n)]
for a,b in itertools.combinations(range(n),2):
    for t in [(2*a-b),(2*b-a),(a+b)//2 if (a+b)%2==0 else -1]:
        if 0<=t<n:
            triples[a][b]|=bit(t)
            triples[b][a]|=bit(t)
checks=0
models=0
contradictory=0
forced=0
for trial in range(720):
    graph=[0]*n
    for a,b in itertools.combinations(range(n),2):
        if rng.randrange(4)==0:
            graph[a]|=bit(b);graph[b]|=bit(a)
    rows=[sum(bit(p) for p in rng.sample(range(n),rng.randint(1,5))) for _ in range(3)]
    blocked=full; feasible=False
    for a,b,c in itertools.product(*(points(row) for row in rows)):
        if graph[a]&bit(b) or graph[b]&bit(c) or graph[a]&bit(c) or triples[a][b]&bit(c):
            continue
        feasible=True
        blocked&=graph[a]|graph[b]|graph[c]|triples[a][b]|triples[a][c]|triples[b][c]
    contradictory+=int(not feasible)
    forced+=blocked.bit_count() if feasible else 0
    for red in range(1<<n):
        checks+=1
        if any(not red&row for row in rows):
            continue
        ps=points(red)
        if any(graph[p]&red for p in ps) or any(triples[a][b]&red for a,b in itertools.combinations(ps,2)):
            continue
        models+=1
        assert feasible and not(red&blocked)
result={"board_width":n,"row_set_systems":720,"all_colouring_cases":checks,"satisfying_colourings":models,
        "row_triple_contradictions":contradictory,"proven_blue_positions_over_feasible_systems":forced,
        "outcome":"success"}
Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+"\n")
print(result)
