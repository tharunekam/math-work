"""Independently replay each selected physical matrix by generic integer elimination."""
import json
from collections import Counter
import random
from puncture_unit_rows import cyclic_three, double_suspended_five, glue, incidence

def selected_rows(tops, receipt):
    seed, omitted, r, s, _ = receipt
    boundary = incidence(tops)
    ordinary = sorted(k for k,v in boundary.items() if len(v)==2)
    if seed:
        random.Random(seed).shuffle(ordinary)
    # A forest edge is selected exactly when its endpoints currently have
    # different colors. This intentionally uses a different forest routine.
    component = list(range(len(tops)))
    selected = []
    for e in ordinary:
        left,right = (component[i] for i,integer in boundary[e])
        if left != right:
            component = [left if c==right else c for c in component]
            if e != omitted:
                selected.append(e)
    selected.append(r)
    if s:
        selected.append(s)
    assert len(set(selected))==len(selected)==len(tops)
    return [dict(boundary[k]) for k in selected]

def absolute_determinant(matrix):
    # Unit pivots in the evolving *full* integer matrix. Each signed Schur
    # complement preserves the absolute determinant. Row and column order
    # does not matter because only its absolute value is tested here.
    while matrix:
        found=None
        for i,row in enumerate(matrix):
            j=next((j for j,v in row.items() if abs(v)==1),None)
            if j is not None and (found is None or len(row)<found[0]):
                found=(len(row),i,j)
                if len(row)==1: break
        if found is None:
            # Rare two-by-two residue can have no unit entry.
            assert len(matrix)==2 and len(matrix[0])==len(matrix[1])==2
            i,j=matrix[0]
            return abs(matrix[0][i]*matrix[1][j]-matrix[0][j]*matrix[1][i])
        _,i,j=found
        target=matrix.pop(i)
        unit=target.pop(j)
        for row in matrix:
            multiplier=row.pop(j,0)*unit
            if multiplier:
                for col,v in target.items():
                    new=row.get(col,0)-multiplier*v
                    if new: row[col]=new
                    elif col in row: del row[col]
    return 1

A,P=cyclic_three()
B,Q=double_suspended_five()
records=json.load(open("puncture-unit-rows.json"))
assert len(records)==1440 and len({(r[0],r[1],tuple(r[2])) for r in records})==1440
results=Counter()
for i,j,perm,*receipt in records:
    x=glue(A,B,P[i],Q[j],perm)
    results[absolute_determinant(selected_rows(x,receipt))]+=1
assert results=={1:1440}
print("independent full 131-square integer determinants",dict(results))
