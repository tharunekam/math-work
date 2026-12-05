"""Build and independently verify a ranked eight-cell observer for a 13-tick wall."""

from collections import deque
from math import gcd
from pathlib import Path

WORD = "0000000101011"
WIDTH = 8
SIZE = 1 << WIDTH
P = len(WORD)
TOTAL = SIZE * P


def transition(v, external):
    phase, state = divmod(v, SIZE)
    bits = [int(WORD[phase]), *((state >> i) & 1 for i in range(WIDTH)), external]
    nxt = sum((bits[i] ^ (bits[i+1] | bits[i+2])) << i for i in range(WIDTH))
    return ((phase+1) % P) * SIZE + nxt


def ordered_components(edges):
    reverse = [[] for _ in edges]
    for x, ys in enumerate(edges):
        for y in ys:
            reverse[y].append(x)
    seen, order = set(), []
    for root in range(TOTAL):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(edges[root]))]
        while stack:
            x, queue = stack[-1]
            y = next(queue, None)
            if y is None:
                order.append(x)
                stack.pop()
            elif y not in seen:
                seen.add(y)
                stack.append((y, iter(edges[y])))
    groups, comp = [], [-1] * TOTAL
    for root in reversed(order):
        if comp[root] != -1:
            continue
        c = len(groups)
        group = [root]
        comp[root] = c
        for x in group:
            for y in reverse[x]:
                if comp[y] == -1:
                    comp[y] = c
                    group.append(y)
        groups.append(group)
    return groups, comp


def build():
    edges = [[transition(v, z) for z in (0, 1)] for v in range(TOTAL)]
    groups, comp = ordered_components(edges)
    ranks = [0] * len(groups)
    modes = [0] * TOTAL
    outputs = {}
    records = []
    for c in reversed(range(len(groups))):
        vs = groups[c]
        exits = {comp[y] for x in vs for y in edges[x] if c != comp[y]}
        assert all(z > c for z in exits)
        ranks[c] = max((ranks[z]+1 for z in exits), default=0)
        if len(vs) == 1:
            continue
        root = min(vs)
        phase, _ = divmod(root, SIZE)
        assert phase == 0
        distance = {root: 0}
        queue = deque([root])
        period = 0
        while queue:
            x = queue.popleft()
            for y in edges[x]:
                if comp[y] != c:
                    continue
                if y in distance:
                    period = gcd(period, abs(distance[x]+1-distance[y]))
                else:
                    distance[y] = distance[x]+1
                    queue.append(y)
        assert period in (13, 26)
        base = 0 if period == 13 else 13
        for x, d in distance.items():
            mode = base + d % period
            ph, row = divmod(x, SIZE)
            obs = int(WORD[ph]) | (row & 1)
            assert outputs.setdefault(mode, obs) == obs
            modes[x] = mode
        records.append((len(vs), period, ''.join(str(outputs[base+i]) for i in range(period))))
    assert set(outputs) == set(range(39))
    rank = [ranks[c] for c in comp]
    for x in range(TOTAL):
        for y in edges[x]:
            assert rank[y] <= rank[x]
            if rank[y] == rank[x]:
                m = modes[x]
                nxt = (m+1) % 13 if m < 13 else 13 + (m-13+1) % 26
                assert modes[y] == nxt
                assert outputs[m] == int(WORD[x//SIZE]) | (x & 1)
    return rank, modes, outputs, sorted(records), max(rank)


def words(table):
    return [sum(table[phase*SIZE+j] << (6*j) for j in range(SIZE)) for phase in range(P)]


def emit(path):
    ranks, modes, outputs, records, peak = build()
    def array(name, data):
        return f"private def {name} : List Nat :=\n  [" + ",\n   ".join(hex(x) for x in words(data)) + "]\n"
    content = array("ranks",ranks) + "\n" + array("modes",modes)
    content += "\nprivate def outputBits : Nat := " + hex(sum(b<<k for k,b in outputs.items())) + "\n"
    path.write_text(content)
    print("components", records, "max rank",peak)

if __name__ == "__main__":
    emit(Path(__file__).with_name("tables.inc"))
