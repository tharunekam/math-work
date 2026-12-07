"""Check the two-centre witnesses and all possible ten-site deletion histograms."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PALETTE = {1, 3, 4, 7, 9}
HUES = range(5)
VERTICES = range(10)
EXPECTED = HERE / "ten-deletion-certificate.json"

def squared(p, q):
    u, v = p[0] - q[0], p[1] - q[1]
    return u*u + u*v + v*v

def colour_matrix(word):
    matrix = [[None]*10 for _ in VERTICES]
    assert len(word) == 45
    for (i,j), label in zip(combinations(VERTICES,2), word, strict=True):
        matrix[i][j] = matrix[j][i] = int(label)
    return matrix

def check_frame(matrix, chart):
    a,b,c = chart["frame"]
    assert len({a,b,c}) == 3
    assert matrix[a][b] == matrix[a][c] == matrix[b][c]
    known = {a:(0,0), b:(1,0), c:(0,1)}
    for new, i, j, old, u, v in chart["steps"]:
        assert new not in known and len({i,j,old}) == 3
        xy = (u,v)
        assert squared(xy,known[old]) > 0
        for centre in (i,j):
            assert matrix[new][centre] == matrix[old][centre]
            assert squared(xy,known[centre]) == squared(known[old],known[centre])
        known[new] = xy
    assert set(chart["levels"]) == PALETTE
    for h,(i,j) in enumerate(chart["witness_edges"]):
        assert i != j and matrix[i][j] == h
        assert squared(known[i],known[j]) == chart["levels"][h]
    for i,j in combinations(known,2):
        assert squared(known[i],known[j]) == chart["levels"][matrix[i][j]]

def compositions(n, k):
    if k == 1:
        yield [n]
        return
    for x in range(n+1):
        for rest in compositions(n-x,k-1):
            yield [x,*rest]

def star_test(index, matrix, accepted):
    base = [sum(matrix[i][j] == h for i,j in combinations(VERTICES,2)) for h in HUES]
    rows = [[matrix[i].count(h) for h in HUES] for i in VERTICES]
    tested, local, exact = 0, [], []
    for q in compositions(10,5):
        tested += 1
        full = [x+y for x,y in zip(base,q)]
        options = []
        for row in rows:
            possible = []
            for h in HUES:
                card = tuple(sorted(full[k] - row[k] - int(k == h) for k in HUES))
                if q[h] and card in accepted:
                    possible.append(h)
            options.append(possible)
        if not all(options):
            continue
        sizes = list(map(len,options))
        local.append({"id":index,"q":q,"full":full,"options":sizes})
        # These input data force a unique hue at each of the ten old points.
        assert all(n == 1 for n in sizes)
        incoming = [opt[0] for opt in options]
        if [incoming.count(h) for h in HUES] != q:
            continue
        regular = (q == [2]*5 and all(rows[i][h] + int(incoming[i] == h) == 2
                                      for i in VERTICES for h in HUES))
        exact.append({"id":index,"q":q,"full":full,"hits":1,"bad":int(not regular)})
    return tested, local, exact

def main():
    evidence = json.loads(EXPECTED.read_text())
    source = json.loads((HERE.parents[1]/evidence["input"]).read_text())["models"]
    models = {m["index"]:colour_matrix(m["word"]) for m in source}
    regular_candidates = evidence["nontriangular_candidates"]
    triangles = evidence["triangular_charts"]
    assert Counter(set(models)) == Counter([r["index"] for r in triangles] + regular_candidates)
    for chart in triangles:
        check_frame(models[chart["index"]],chart)
    accepted = {tuple(h) for h in evidence["allowed_sorted_deletion_histograms"]}
    measured_histograms = set()
    for idx in regular_candidates:
        matrix = models[idx]
        total = Counter(matrix[i][j] for i,j in combinations(VERTICES,2))
        measured_histograms.add(tuple(sorted(total.values())))
    assert measured_histograms == accepted
    tested, local, exact = 0, [], []
    for idx in regular_candidates:
        n, possibilities, results = star_test(idx,models[idx],accepted)
        tested += n
        local.extend(possibilities)
        exact.extend(results)
    assert tested == evidence["star_vectors_examined"] == 5005
    assert local == evidence["locally_possible"]
    assert exact == evidence["consistent"] == [
        {"id":139,"q":[2]*5,"full":[11]*5,"hits":1,"bad":0}]
    print(f"{len(triangles)} triangular ten-site charts, "
          f"{sum(len(c['steps']) for c in triangles)} reflections, "
          f"{tested} star count vectors, {len(local)} rowwise candidates, one regular solution.")

if __name__ == "__main__":
    main()
