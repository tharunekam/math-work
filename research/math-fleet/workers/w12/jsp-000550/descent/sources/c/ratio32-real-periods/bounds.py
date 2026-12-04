"""Rational checks of branch isolation and all bounds consumed by the height proof."""
from fractions import Fraction as Q
from math import comb
import json
from pathlib import Path

F=[81,96,0,-300,0,96,36]


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def shifted(center):
    pw=[(Q(1),Q(0))]
    for _ in range(6):
        pw.append(mul(pw[-1],center))
    return [(sum(F[n]*comb(n,i)*pw[n-i][0] for n in range(i,7)),
             sum(F[n]*comb(n,i)*pw[n-i][1] for n in range(i,7))) for i in range(7)]


def verify_discs():
    centers=[(-2012,1273),(-397,429),(1076,72)]
    r=Q(1,100)
    for u,v in centers:
        q=shifted((Q(u,1000),Q(v,1000)))
        upper=sum((abs(a)+abs(b))*r**k for k,(a,b) in enumerate(q) if k!=1)
        lower=max(abs(x) for x in q[1])*r
        assert upper<lower
        assert Q(v,1000)-r>Q(1,20)
        assert Q(u*u+v*v,1000**2)<(4-r)**2


def load(path):
    doc=json.loads(Path(path).read_text())
    scale=10**doc.pop('denominator_power_of_ten')
    return {k:[[(Q(int(a),scale),Q(int(b),scale)) for a,b in row] for row in rows]
            for k,rows in doc.items()}


def mag(v):
    return max(abs(v[0]),abs(v[1]))


verify_discs()
coarse=load('periods64.json')
fine=load('periods512.json')
for k,rows in fine.items():
    for i,row in enumerate(rows):
        for j,(a,b) in enumerate(row):
            c,d=coarse[k][i][j]
            assert c<=a<=b<=d and b-a<=Q(2,10**512)
P=fine['real_period_columns']
Pinv=fine['inverse_real_period_matrix']
logs=fine['two_point_logs_rows']
metric=fine['canonical_2theta_hermitian_matrix']
assert max(mag(v) for row in P+logs for v in row)<Q(9,10)
assert max(sum(mag(v) for v in row) for row in Pinv)<2
assert max(sum(mag(v) for v in row) for row in P)<2
for i in range(2):
    assert metric[i][i][0]-mag(metric[i][1-i])>11
    assert metric[i][i][1]+mag(metric[i][1-i])<18
qmax=max(sum(z*mag(row[i])*mag(row[j])
             for i,arow in enumerate(metric) for j,v in enumerate(arow) for z in [mag(v)])
         for row in logs+list(map(list,zip(*P))))
assert qmax<17
print(json.dumps({'complex_branch_discs':6,'real_lattice_rank':2,
 'period_and_chosen_log_entry_abs_lt':'9/10','period_matrix_max_row_sum_lt':2,
 'inverse_period_matrix_max_row_sum_lt':2,'canonical_metric_eigenvalues_strictly_between':[11,18],
 'largest_squared_2theta_norm_of_eight_logs_lt':17,'certified_decimal_places':512},indent=2))
