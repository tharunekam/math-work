"""Count raw coordinate vectors on the sixteen candidate full two-coverings modulo eight."""
from itertools import product
import json


def main():
    classes = [-2, -1, 1, 2]
    survivors = set()
    rows = []
    for a, b in product(classes, repeat=2):
        c = {4: 1, -4: -1}.get(a*b, a*b)
        witnesses = []
        for u, v, z, w in product(range(8), repeat=4):
            if all(k % 2 == 0 for k in (u, v, z, w)):
                continue
            if (a*u*u - b*v*v - w*w) % 8 or (c*z*z - a*u*u - w*w) % 8:
                continue
            witnesses.append([u, v, z, w])
        if witnesses:
            survivors.add((a, b))
        rows.append({"a": a, "b": b, "c": c, "primitive_solutions_mod8": len(witnesses),
                     "first_witness_mod8": witnesses[0] if witnesses else None})
    assert survivors == {(-1,-2), (-1,-1), (1,1), (1,2)}
    print(json.dumps({"curve":"32.a3", "residue_vectors_tested":16*8**4, "rows":rows}, indent=2))


if __name__ == "__main__":
    main()
