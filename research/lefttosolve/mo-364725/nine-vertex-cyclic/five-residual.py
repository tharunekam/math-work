#!/usr/bin/env python3
"""Resolve the four exceptional order-five orbits and independently verify each witness."""
import json
import sys
from sympy import Matrix
from enumerate import TETRAHEDRA, TRIANGLES
from residual import signed_matrix, pivot_rows


def image(face, k):
    return tuple(sorted((x+k)%5 if x<5 else x for x in face))


groups = sorted({tuple(sorted({image(f,k) for k in range(5)})) for f in TETRAHEDRA})
assert len(groups)==26
with open(sys.argv[1]) as f:
    candidates = json.load(f)["residual"]
assert sum(size for _,size in candidates)==192
answers = []
for mask, size in candidates:
    forced = [f for i,g in enumerate(groups) if mask>>i & 1 for f in g]
    fixed = False
    for apex in (8,7,6,5,0):
        rows = signed_matrix(forced, TRIANGLES, apex)
        # Row choices are physical triangles. A unit integer determinant
        # supplies the remaining apex tetrahedra required for a completion.
        order = sorted(range(len(rows)),key=lambda i:sum(x!=0 for x in rows[i]))
        selected = pivot_rows(rows,order,2)
        assert len(selected)==len(forced)
        det = Matrix([rows[i] for i in selected]).det(method="domain-ge")
        if abs(det)==1:
            answers.append(dict(mask=mask,labeled_families=size,apex=apex,rows=sorted(selected)))
            fixed=True
            break
        for p in (3,5,7,11,13,17,19,23,29,31,37,41,43):
            rank = len(pivot_rows(rows,range(len(rows)),p))
            if rank<len(forced):
                answers.append(dict(mask=mask,labeled_families=size,prime=p,rank=rank,
                                    tetrahedra=len(forced)))
                fixed=True
                break
        if fixed: break
    if not fixed:
        answers.append(dict(mask=mask,labeled_families=size,unresolved=True))
print(json.dumps(answers,separators=(",",":")))
