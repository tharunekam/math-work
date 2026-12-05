"""Reconstruct the finite phase certificate independently of Lean."""
from hashlib import sha256
import json
from pathlib import Path
import re

P, WIDTH, WORD = 11, 6, 13
M = 1 << WIDTH
N = P*M
def bit(word, i):
    return (word >> i) & 1
def transitions(v):
    phase, row = divmod(v, M)
    center = bit(WORD, phase)
    next_phase = (phase+1) % P
    return [next_phase*M+((((row << 1) | center) ^
            (row | ((row >> 1) | (outside << (WIDTH-1))))) % M) for outside in range(2)]
edges = [transitions(v) for v in range(N)]
discovery = [-1]*N
low = [-1]*N
stack = []
active = set()
components = []
component = [None]*N
count = 0
def dfs(v):
    global count
    discovery[v] = low[v] = count
    count += 1
    stack.append(v)
    active.add(v)
    for z in edges[v]:
        if discovery[z] == -1:
            dfs(z)
            low[v] = min(low[v], low[z])
        elif z in active:
            low[v] = min(low[v], discovery[z])
    if low[v] == discovery[v]:
        items = []
        while True:
            z = stack.pop()
            active.remove(z)
            component[z] = len(components)
            items.append(z)
            if z == v:
                break
        components.append(items)
for v in range(N):
    if discovery[v] == -1:
        dfs(v)
heights = [0]*len(components)
core = {}
for i, items in enumerate(components):
    successors = {component[z] for v in items for z in edges[v]} - {i}
    assert all(j<i for j in successors)
    heights[i] = max((heights[j]+1 for j in successors), default=0)
    if len(items)>1 or items[0] in edges[items[0]]:
        seen = [set() for _ in range(P)]
        for v in items:
            phase, row = divmod(v, M)
            left = bit(WORD, (phase+1)%P) ^ (bit(WORD, phase) | (row&1))
            seen[phase].add(left)
        assert all(len(x)==1 for x in seen)
        core[i] = sum(next(iter(x))<<j for j,x in enumerate(seen))
words = sorted(core.values(), reverse=True)
rank = [heights[component[v]] for v in range(N)]
kind = [words.index(core[component[v]]) if component[v] in core else 2 for v in range(N)]
assert len(words)==2
for v in range(N):
    phase, row = divmod(v, M)
    for z in edges[v]:
        if rank[z] >= rank[v]:
            assert rank[z] == rank[v] and kind[z] == kind[v] and kind[v]<2
            assert bit(words[kind[v]], phase) == (bit(WORD,(phase+1)%P) ^ (bit(WORD,phase)|(row&1)))
def pack(values, width):
    return sum(x << (width*i) for i,x in enumerate(values))
here=Path(__file__).resolve().parent
source=here/'W51Word13Certificate.lean'
if not source.exists():
    source=here.parent/'native-lean/W51Word13Certificate.lean'
text=source.read_text()
for name, values, width in [('ranks',rank,5),('classes',kind,2)]:
    embedded = int(re.search(r'private def '+name+r' : Nat := (0x[0-9a-f]+)',text)[1],16)
    assert embedded == pack(values,width)
report = dict(period=P,black_residues=[i for i in range(P) if bit(WORD,i)],eastern_cells=WIDTH,
    states=N,all_transitions=2*N,distinct_edges=sum(len(set(z)) for z in edges),
    strongly_connected_components=len(components),number_of_recurrent_components=len(core),
    recurrent_components=[dict(vertices=len(components[i]),western_word=core[i]) for i in core],
    maximum_rank=max(rank),lean_source_sha256=sha256(source.read_bytes()).hexdigest())
print(json.dumps(report,indent=2))
