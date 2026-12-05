"""Four-row necessary condition for a 27-point plane stabilized by C3.

Input to four_row_obstructions: the 36 dictionaries {row:phase} representing
the nonvertical line orbits, with rows labelled 0 through 8 and phases in F3.
Each dictionary is defined up to adding a constant to all its phases.
"""

from itertools import combinations
from pathlib import Path
import json


def four_row_obstructions(templates):
    join = {}
    pair = {}
    for template in templates:
        for a, b in combinations(sorted(template), 2):
            c, = set(template) - {a, b}
            for x, y in [(a, b), (b, a)]:
                key = x, y, (template[y] - template[x]) % 3
                if key in join:
                    raise ValueError("a pair of points occurs in two input line orbits")
                join[key] = c, (template[c] - template[x]) % 3
            projected = pair.setdefault((a, b), {})
            if c in projected:
                raise ValueError("the projected row design has a repeated triple")
            projected[c] = template
    if len(pair) != 36 or any(len(t) != 3 for t in pair.values()):
        raise ValueError("the input is not a simple 2-(9,3,3) projected design")

    def third(i, x, j, y):
        neighbor, phase = join[i, j, (y - x) % 3]
        return neighbor, (x + phase) % 3

    defects = []
    for (k, l), choices in sorted(pair.items()):
        for i, j in combinations(sorted(choices), 2):
            t, u = choices[j], choices[i]
            ik, il = (t[k] - t[j]) % 3, (t[l] - t[j]) % 3
            jk, jl = (u[k] - u[i]) % 3, (u[l] - u[i]) % 3
            m, p = third(i, ik, j, jk)
            n, q = third(i, il, j, jl)
            assert m != n
            if (m == l) != (n == k) or (m == l and p != q):
                defects.append(dict(i=i, j=j, k=k, l=l, u=m, v=n, p=p, q=q,
                                    ij=0, ik=ik, il=il, jk=jk, jl=jl))
    return defects


def bose_templates(triples):
    """The oriented triple (a,b,c) has phases (0,0,1), with c the head."""
    return [{a: 0, b: 0, c: 1} for a, b, c in triples]


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[2] / "constructions" / "bose-fragment.json"
    source = json.loads(path.read_text())
    rows = [tuple(x) for x in source["sidon_rows"]]
    templates = [{rows.index(tuple(v[:-1])): v[-1] for v in seed}
                 for seed in source["long_orbit_seeds"]]
    direct = four_row_obstructions(templates)
    encoded = four_row_obstructions(bose_templates(source["bose_triples"]))
    assert direct == encoded
    print(json.dumps({"row_pencils_tested": 108, "failures": len(direct),
                      "first": direct[0]}, sort_keys=True))
