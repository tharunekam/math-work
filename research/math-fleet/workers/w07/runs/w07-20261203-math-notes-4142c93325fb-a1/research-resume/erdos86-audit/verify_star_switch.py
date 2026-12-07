"""Exact single-bipartition switching test on the reported seven-cube."""
from collections import deque
from itertools import combinations, product
from pathlib import Path
import runpy

q = runpy.run_path(str(Path(__file__).with_name('verify_q7.py')))
n, retained, degree = q['N'], q['retained'], q['degree']


def closure_gain(vertices, implications, forbidden, break_ties=False):
    source, sink = 1 << n, (1 << n) + 1
    cap = [{} for _ in range(sink+1)]
    def arc(x,y,c):
        cap[x][y] = cap[x].get(y,0) + c
        cap[y].setdefault(x,0)
    weights = {v:n-2*degree(v) for v in vertices}
    if break_ties:
        weights = {v: (len(vertices)+1)*w+1 for v,w in weights.items()}
    positive = sum(w for w in weights.values() if w>0)
    for v, w in weights.items():
        if w>0:
            arc(source,v,w)
        elif w<0:
            arc(v,sink,-w)
    for v,w in implications:
        arc(v,w,positive+1)
    for v in forbidden:
        arc(v,sink,positive+1)
    flow = 0
    while True:
        pred = {source:None}
        queue = deque([source])
        while queue and sink not in pred:
            v = queue.popleft()
            for w,c in cap[v].items():
                if c and w not in pred:
                    pred[w] = v
                    queue.append(w)
        if sink not in pred:
            break
        path = []
        w = sink
        while w != source:
            v = pred[w]
            path.append((v,w))
            w = v
        gain = min(cap[v][w] for v,w in path)
        flow += gain
        for v,w in path:
            cap[v][w] -= gain
            cap[w][v] += gain
    return positive-flow


for parity in (0,1):
    vertices = [v for v in range(1 << n) if v.bit_count() % 2 == parity]
    implications, clashes = [], []
    for v in vertices:
        for i, j in combinations(range(n), 2):
            w = v ^ (1 << i) ^ (1 << j)
            if w < v:
                continue
            a = retained(i,v) + retained(j,v)
            b = retained(i,w) + retained(j,w)
            if (a,b) == (0,0):
                clashes.append((v,w))
            elif (a,b) == (2,0):
                implications.append((w,v))
            elif (a,b) == (0,2):
                implications.append((v,w))
    # Choosing a forbidden endpoint in each clash covers all feasible switching sets.
    gains = [closure_gain(vertices, implications, forbidden) for forbidden in product(*clashes)]
    print('parity',parity,'implications',len(implications),'clashes',clashes,
          'gains',gains,'gain even without clashes',closure_gain(vertices,implications,[]),
          'largest zero-gain switching even without clashes',closure_gain(vertices,implications,[],True))
    assert closure_gain(vertices,implications,[],True) == 2
    alternatives = []
    for size in (1,2):
        for vs in combinations(vertices,size):
            subset = set(vs)
            if any(v in subset and w not in subset for v,w in implications):
                continue
            if any(v in subset and w in subset for v,w in clashes):
                continue
            if sum(n-2*degree(v) for v in subset) != 0:
                continue
            h = q['EDGES'] ^ {(i, v & ~(1<<i)) for v in subset for i in range(n)}
            deg = [0] * (1 << n)
            for i,v in h:
                deg[v] += 1
                deg[v^(1<<i)] += 1
            defect = (sum((2*x-n)**2 for x in deg)-n*(1<<n))//8
            alternatives.append((vs,defect))
    print('equal cardinality alternatives with defect',alternatives)
