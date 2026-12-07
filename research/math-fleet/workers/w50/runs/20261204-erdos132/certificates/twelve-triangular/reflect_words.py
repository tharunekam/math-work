"""Produce a short Euclidean reflection witness for each nonregular eleven-point word."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CATALOGUE = HERE.parents[1] / "finite/ElevenCappedCatalogue.lean"
TARGET = {1, 3, 4, 7, 9}
SITES = range(11)
EDGES = list(combinations(SITES, 2))

def difference(p, q):
    return p[0] - q[0], p[1] - q[1]

def norm(p):
    a, b = p
    return a*a + a*b + b*b

def reflect(p, a, b):
    u, v = difference(p, a)
    s, t = difference(b, a)
    factor = Fraction(2*u*s + u*t + v*s + 2*v*t, norm((s,t)))
    return 2*a[0] - p[0] + factor*s, 2*a[1] - p[1] + factor*t

def pack(p):
    return [[x.numerator, x.denominator] for x in map(Fraction, p)]

def read_words():
    text = CATALOGUE.read_text().split("def words : List Nat := [", 1)[1].split("]", 1)[0]
    words = list(map(int, re.findall(r"[0-9]+", text)))
    assert len(words) == len(set(words)) == 31
    return words

def proof(index, word):
    edges = {e: word // 5**k % 5 for k,e in enumerate(EDGES)}
    def hue(i, j):
        return edges[min(i,j), max(i,j)]
    counts = Counter(edges.values())
    short, multiplicity = counts.most_common(1)[0]
    if multiplicity == 11:
        assert all(Counter(hue(i,j) for j in SITES if i != j) == {k: 2 for k in range(5)} for i in SITES)
        return {"index": index, "word": str(word), "regular": True}
    def measured(placed):
        lengths, witnesses = {}, {}
        for i,j in combinations(placed,2):
            h, d = hue(i,j), norm(difference(placed[i],placed[j]))
            assert h not in lengths or d == lengths[h]
            lengths[h] = d
            witnesses[h] = [i,j]
        return lengths, witnesses
    certificates = []
    for a,b,c in combinations(SITES,3):
        if not hue(a,b) == hue(a,c) == hue(b,c) == short:
            continue
        sites = {a: (0,0), b: (1,0), c: (0,1)}
        steps = []
        while True:
            lengths, witnesses = measured(sites)
            if len(lengths) == 5:
                assert set(lengths.values()) == TARGET
                certificates.append({"index": index, "word": str(word), "frame": [a,b,c],
                    "short_hue": short, "steps": list(steps),
                    "levels": [int(lengths[h]) for h in range(5)],
                    "witness_edges": [witnesses[h] for h in range(5)]})
                break
            moves = []
            for v in set(SITES)-sites.keys():
                for i,j in combinations(sites,2):
                    for w in sites:
                        if w in (i,j) or hue(v,i) != hue(w,i) or hue(v,j) != hue(w,j):
                            continue
                        position = reflect(sites[w],sites[i],sites[j])
                        score = len({hue(v,z) for z in sites} - lengths.keys())
                        moves.append((-score,norm(difference(sites[i],sites[j])),v,i,j,w,position))
            if not moves:
                break
            _,_,v,i,j,w,new = min(moves)
            assert new not in sites.values()
            for z in (i,j):
                assert norm(difference(new,sites[z])) == norm(difference(sites[w],sites[z]))
            steps.append({"site":v,"centres":[i,j],"mirror_of":w,"coordinates":pack(new)})
            sites[v] = new
    assert certificates
    return min(certificates,key=lambda c:len(c["steps"]))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",type=Path,help="compare with a saved certificate")
    args=parser.parse_args()
    rows=[proof(i,w) for i,w in enumerate(read_words())]
    counts=Counter(len(r["steps"]) for r in rows if "steps" in r)
    assert len(rows)==31 and sum(counts.values())==30 and max(counts)==4
    result={"regular_index":next(r["index"] for r in rows if r.get("regular")),
        "reflections_per_chart":dict(sorted(counts.items())),"charts":rows}
    if args.check:
        assert json.loads(args.check.read_text())==json.loads(json.dumps(result))
    else:
        print(json.dumps(result,indent=2))

if __name__=="__main__":
    main()
