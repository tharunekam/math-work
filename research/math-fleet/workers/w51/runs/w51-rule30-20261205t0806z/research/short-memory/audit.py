"""Reproduce the finite Rule 30 forcing language and the resulting decision graph."""
from collections import deque
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def cone_output(n, word, seed):
    """East-low integer row, prescribed chronological center word, first eastern bit."""
    x = seed
    for k in range(n):
        x = ((x << 1) | ((word >> k) & 1)) ^ (x | (x >> 1))
    return x & 1


def literal_output(n, word, seed):
    """Scalar shrinking triangle with only the n+1 causally relevant initial sites."""
    row = [(seed >> j) & 1 for j in range(n + 1)]
    for k in range(n):
        left = (word >> k) & 1
        row = [(left if j == 0 else row[j-1]) ^ (x | row[j+1]) for j, x in enumerate(row[:-1])]
    return row[0]


def possible(n):
    """Unions of all reachable finite rows, grouped by their prescribed driver prefix."""
    states = {0: set(range(1 << (n+1)))}
    for k in range(n):
        mask = (1 << (n-k)) - 1
        more = {}
        for word, rows in states.items():
            for b in range(2):
                more[word + (b << k)] = {
                    (((x << 1) | b) ^ (x | (x >> 1))) & mask for x in rows
                }
        states = more
    for w, choices in states.items():
        assert choices == {cone_output(n, w, x) for x in range(1 << (n+1))}
        if len(choices) == 1:
            assert choices == {literal_output(n, w, x) for x in range(1 << (n+1))}
        else:
            colors = set()
            for x in range(1 << (n+1)):
                colors.add(literal_output(n, w, x))
                if len(colors) == 2:
                    break
            assert colors == choices
    return states


def step(n, w, b):
    return (w >> 1) | (b << (n - 1)) if n else 0


def graph(n, possibles):
    return {w: [(b, step(n, w, b)) for b in range(2) if b or len(z)==1]
            for w, z in possibles.items()}


def pruned(g):
    incoming = dict.fromkeys(g, 0)
    for edges in g.values():
        for _, v in edges:
            incoming[v] += 1
    queue = deque(w for w, d in incoming.items() if not d)
    while queue:
        for _, v in g[queue.popleft()]:
            incoming[v] -= 1
            if not incoming[v]:
                queue.append(v)
    return {w for w, d in incoming.items() if d}


def main():
    points = json.loads((HERE / "physical-points.json").read_bytes())["points"]
    row = [1]
    for _ in range(2513):
        x = row[-1]
        row.append((x << 2) ^ ((x << 1) | x))
    result = []
    for n in range(10):
        masks = possible(n)
        g = graph(n, masks)
        core = pruned(g)
        record = {"n":n, "forced_zero":sum(z=={0} for z in masks.values()),
                  "forced_one":sum(z=={1} for z in masks.values()),"core":len(core)}
        if n <= 8:
            assert core == {(1<<n)-1}
            assert all(len(masks[v])==2 for edges in g.values() for _,u in edges for _,v in g[u])
            if n==8:
                assert (1, step(n,24,1)) in g[24] and (0,step(n,step(n,24,1),0)) in g[step(n,24,1)]
        else:
            all_black=511
            expected={all_black} | {all_black ^ (1<<j) for j in range(9)} | {all_black ^ (3<<j) for j in range(8)}
            assert core==expected
            assert {w for w in core if len(masks[w])==1}=={255,511}
            assert all(v in core for w in core for _,v in g[w])
            rank=dict.fromkeys(core,0)
            while len(rank)<512:
                added={w:1+max(rank[v] for _,v in edges) for w,edges in g.items()
                       if w not in rank and all(v in rank for _,v in edges)}
                assert added
                rank.update(added)
            assert max(rank.values())==10
            w=int("000110000"[::-1],2)
            for i,b in enumerate(map(int,"0001111111")):
                assert rank[w]==10-i and (b,step(n,w,b)) in g[w]
                w=step(n,w,b)
            assert w in core
            w=all_black
            for b in map(int,"0111111111"):
                assert (b,step(n,w,b)) in g[w]
                w=step(n,w,b)
            assert w==all_black
            record["transient"]=10
        if n in (8,9):
            P=points[str(n)]
            assert len(P)==2**(n+1)
            end=0
            for tag, point in enumerate(P):
                w,z=divmod(tag,2)
                assert (point is not None)==(z in masks[w])
                if point is None:
                    continue
                a,j=point
                assert j>=0 and abs(j-a)<=128
                assert all(((row[a+k]>>(j+k))&1)==((w>>k)&1) for k in range(n))
                assert ((row[a+n]>>(j+n+1))&1)==z
                end=max(end,a+n)
            record["physical_pairs"]=sum(p is not None for p in P)
            record["latest_witness"]=end
        result.append(record)
    assert [(r["forced_zero"],r["forced_one"]) for r in result]==[(0,0)]*7+[(1,1),(3,3),(11,11)]
    assert [(r["physical_pairs"],r["latest_witness"]) for r in result[-2:]]==[(506,348),(1002,2513)]
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
