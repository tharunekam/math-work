#!/usr/bin/env python3
"""Exact chamber replacements for order-eleven signed simplicial minors."""
from itertools import combinations
import json

EXAMPLES = (
    ((153,170,180,184,198,201,202,209,212,226,228),
     (217,230,234,244,185,186,188,203,206,213,214)),
    ((154,172,177,184,198,202,204,209,212,225,226),
     (206,241,185,186,188,213,214,218,227,230,236)),
    ((312,337,356,368,394,401,408,420,424,450,452),
     (440,484,369,372,376,409,426,428,454,458,465)),
)

def incidence(row, chamber):
    omitted = chamber ^ row
    if row & chamber != row or omitted.bit_count() != 1:
        return 0
    return (-1) ** (row & (omitted - 1)).bit_count()

def determinant(matrix):
    a = [r[:] for r in matrix]
    if not a:
        return 1
    previous, sign = 1, 1
    for j in range(len(a)-1):
        pivot = next((i for i in range(j,len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j],a[pivot] = a[pivot],a[j]
            sign = -sign
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                n = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                q,r = divmod(n,previous)
                assert not r
                a[i][k] = q
        previous = a[j][j]
    return sign*a[-1][-1]

def examine(rows, chambers):
    support = 0
    for r in rows:
        support |= r
    ground = [i for i in range(support.bit_length()) if (1<<i)&support]
    extra = support.bit_length()
    cols = [sum(1<<x for x in s) for s in combinations(ground,5)]
    cols += [r | (1<<extra) for r in rows]
    matrix = [[incidence(r,t) for t in chambers] for r in rows]
    det = determinant(matrix)
    assert abs(det) == 5
    cof = [[(-1)**(i+j)*determinant([r[:j]+r[j+1:] for h,r in enumerate(matrix) if h!=i])
            for i in range(len(rows))] for j in range(len(rows))]
    assert all(sum(c*matrix[i][k] for i,c in enumerate(cof[j])) == (det if j==k else 0)
               for j in range(len(rows)) for k in range(len(rows)))
    summary = {"old_ground": [0,0], "one_new_vertex": [0,0]}
    units = []
    for t in cols:
        b = [incidence(r,t) for r in rows]
        v = [sum(x*y for x,y in zip(c,b)) for c in cof]
        in_lattice = all(x%det==0 for x in v)
        summary["one_new_vertex" if t & (1<<extra) else "old_ground"][int(not in_lattice)] += 1
        if in_lattice:
            continue
        j = next((i for i,d in enumerate(v) if abs(d)==1),None)
        assert j is not None, (rows,t,v)
        replaced = [r[:] for r in matrix]
        for i,c in enumerate(b):
            replaced[i][j]=c
        assert determinant(replaced)==v[j]
        units.append(dict(chamber=t,replace=chambers[j],determinant=v[j]))
    return dict(rows=rows,chambers=chambers,support=ground,extra_label=extra,
                determinant=det,lattice_then_unit_counts=summary,unit_replacements=units)

if __name__=="__main__":
    print(json.dumps([examine(r,t) for r,t in EXAMPLES],indent=2))
