"""Verify projective spectra by integral coefficient expansion of the indicated planar Gram minors."""
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
import sys

def product(x, y):
    result = Counter()
    for a, c in x.items():
        for b, d in y.items():
            result[a + b] += c*d
    return result

def verify(case):
    k = case["k"]
    sites = [[None]*9 for _ in range(9)]
    it = iter(map(int, case["word"]))
    for i in range(9):
        for j in range(i+1,9):
            sites[i][j] = sites[j][i] = next(it)
    assert next(it, None) is None
    assert set(map(int,case["word"])) == set(range(k))
    def entry(i,j):
        q = Counter()
        for a,b,s in [(0,i,1),(0,j,1),(i,j,-1)]:
            colour = sites[a][b]
            if colour is not None:
                q[8**colour] += s
        return q
    def gram(rows,cols):
        total = Counter()
        for p in permutations(range(3)):
            parity = sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))%2
            v = Counter({0: (-1)**parity})
            for i in range(3):
                v = product(v,entry(rows[i],cols[p[i]]))
            total.update(v)
        return total
    def var(i):
        return Counter({8**i:1})
    basis = case["basis"]
    minors = [gram(b["r"],b["c"]) if "r" in b else None for b in basis]
    completed = {}
    for q in case["equations"]:
        target = Counter(dict(q["polynomial"]))
        rhs = Counter()
        for index, weight in q["combination"]:
            obj, val = basis[index], minors[index]
            if val is None:
                v = completed[obj["label"]]
                e = sum(8**i for i in obj["monomial"])
                val = Counter({m+e:c for m,c in v.items()})
            rhs.update({m:int(weight)*c for m,c in val.items()})
        lhs = target
        for i,j in q["factors"]:
            assert 0 <= i < k and (j==-1 or 0<=j<i)
            h = var(i)
            if j>=0:
                h.subtract(var(j))
            lhs = product(lhs,h)
        den = int(q["denominator"])
        assert den > 0 and all(den*lhs[m] == rhs[m] for m in set(lhs)|set(rhs)), (case["id"],q["i"])
        if q["kind"] == "coordinate":
            completed[q["i"]]=target
    assert {q["i"] for q in case["equations"]} == set(range(1,k))

if __name__ == "__main__":
    base = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
    total = equations = 0
    for path in sorted(base.glob("mixed-gram-equations-*.jsonl")):
        for line in path.read_text().splitlines():
            case = json.loads(line)
            verify(case)
            total += 1
            equations += len(case["equations"])
    print(f"Exact integer identities verified for {total} words, {equations} coordinate or normalized minimal equations")
    assert (total,equations)==(470,2313)
