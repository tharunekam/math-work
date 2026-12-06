"""Check order-35 cage witnesses and replay the registered finite model invariants."""
from collections import deque
from itertools import combinations
import hashlib
import json
from pathlib import Path
import re
import sys


ORDER = 35
UPSTREAM_BLOB = "c8d6e2b17edd334aca4e02370ba035aa93f27e95"


def load_registered(path):
    data = Path(path).read_bytes()
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if oid != UPSTREAM_BLOB:
        raise ValueError("Unexpected registered Lean reduction")
    declaration = data.decode().split("def H2 : Prop :=", 1)[1].split("∀ R :", 1)[0]
    def vectors(part):
        vs = [[int(s) for s in word.split(",")] for word in re.findall(r"#v\[([\d\s,]+)\]", part)]
        if len(vs) != 3 or any(not permutation(v) for v in vs):
            raise ValueError("Expected three permutations in each model family")
        return vs
    b, c = map(vectors, declaration.split("let c :", 1))
    return [{"t": i, "b": b[i], "c": c[i]} for i in range(3)]


def permutation(values):
    return (isinstance(values, list) and len(values) == ORDER
            and all(type(v) is int for v in values) and sorted(values) == list(range(ORDER)))


def model_rows(model):
    return [{x, model["b"][x], model["c"][x]} for x in range(ORDER)]


def incidence_matrix(rows):
    return [[y in row for y in range(ORDER)] for row in rows]


def check_witness(relation, witness, models):
    """Check exactly the existential implication in H2, allowing the specified side flip."""
    if not isinstance(relation, list) or len(relation) != ORDER:
        return False
    if any(not isinstance(row, list) or len(row) != ORDER or
           any(type(edge) is not bool for edge in row) for row in relation):
        return False
    if not isinstance(witness, dict) or set(witness) != {"t", "flip", "p", "l"}:
        return False
    t, flip, p, l = (witness[key] for key in ("t", "flip", "p", "l"))
    if type(t) is not int or t not in range(3) or type(flip) is not bool:
        return False
    if not permutation(p) or not permutation(l):
        return False
    return all(relation[p[y]][l[x]] if flip else relation[p[x]][l[y]]
               for x, row in enumerate(model_rows(models[t])) for y in row)


def graph(rows):
    result = [set() for _ in range(2 * ORDER)]
    for x, ys in enumerate(rows):
        for y in ys:
            result[x].add(ORDER + y)
            result[ORDER + y].add(x)
    return result


def shortest_cycle(g):
    """Remove each undirected edge and take the shortest alternate endpoint path."""
    best = None
    for x in range(ORDER):
        for y in sorted(g[x]):
            queue = deque([x])
            prev = {x: None}
            while queue and y not in prev:
                a = queue.popleft()
                for b in sorted(g[a]):
                    if (a == x and b == y) or b in prev:
                        continue
                    prev[b] = a
                    queue.append(b)
            if y in prev:
                cycle = [y]
                while cycle[-1] != x:
                    cycle.append(prev[cycle[-1]])
                cycle.reverse()
                if best is None or len(cycle) < len(best):
                    best = cycle
    return best


def discrete_rooted_edges(g):
    """Count oriented edges separated into 70 singleton color classes after nine refinements."""
    count = 0
    for x, row in enumerate(g):
        for y in row:
            colors = [0] * len(g)
            colors[x], colors[y] = 1, 2
            for _ in range(9):
                keys = [(colors[v], *sorted(colors[n] for n in g[v])) for v in range(len(g))]
                ids = {k: i for i, k in enumerate(sorted(set(keys)))}
                colors = [ids[k] for k in keys]
            count += len(set(colors)) == len(g)
    return count


def normalized(rows, t, flip):
    """Construct a matrix satisfying the exact pinned-column premise and an H2 witness."""
    if flip:
        rows = [{x for x, row in enumerate(rows) if y in row} for y in range(ORDER)]
    first_columns = sorted(rows[0])
    col_order = first_columns + [i for i in range(ORDER) if i not in first_columns]
    row_order = [0]
    for y in first_columns:
        row_order.extend(x for x in range(1, ORDER) if y in rows[x])
    assert len(set(row_order)) == 7
    row_order += [x for x in range(ORDER) if x not in row_order]
    p = [row_order.index(x) for x in range(ORDER)]
    l = [col_order.index(y) for y in range(ORDER)]
    normalized_rows = [{l[y] for y in rows[x]} for x in row_order]
    R = incidence_matrix(normalized_rows)
    assert all(R[x][j] == (x in {0, 2*j+1, 2*j+2}) for x in range(ORDER) for j in range(3))
    return R, {"t": t, "flip": flip, "p": p, "l": l}


def audit(models):
    results = []
    for m in models:
        rows = model_rows(m)
        g = graph(rows)
        assert all(len(ns) == 3 for ns in g)
        linked = [{y for y in range(ORDER) if x != y and rows[x] & rows[y]} for x in range(ORDER)]
        for x, y in combinations(range(ORDER), 2):
            assert len(rows[x] & rows[y]) <= 1 and len(linked[x] & linked[y]) <= 1
        cycle = shortest_cycle(g)
        assert len(cycle) == 10 and len(set(cycle)) == 10
        assert all(b in g[a] for a, b in zip(cycle,cycle[1:] + cycle[:1]))
        d = discrete_rooted_edges(g)
        witnesses = []
        for flip in (False, True):
            R, w = normalized(rows, m["t"], flip)
            assert check_witness(R, w, models)
            assert not check_witness([[False] * ORDER for _ in range(ORDER)], w, models)
            assert not check_witness(R, dict(w, p=[0]*ORDER), models)
            witnesses.append(w)
        results.append({"t": m["t"], "vertices": len(g), "edges": sum(map(len,g))//2,
                        "degrees": [3], "girth": len(cycle), "shortest_cycle": cycle,
                        "discrete_oriented_edges_at_round_9": d, "normalized_examples": witnesses})
    assert [r["discrete_oriented_edges_at_round_9"] for r in results] == [0, 144, 80]
    return {"upstream_blob": UPSTREAM_BLOB, "models": results}


if __name__ == "__main__":
    models = load_registered(sys.argv[1])
    if len(sys.argv) == 4:
        relation = json.loads(Path(sys.argv[2]).read_text())
        witness = json.loads(Path(sys.argv[3]).read_text())
        print(json.dumps({"accepts":check_witness(relation,witness,models)}))
        raise SystemExit(0 if check_witness(relation,witness,models) else 1)
    print(json.dumps(audit(models), indent=2))
