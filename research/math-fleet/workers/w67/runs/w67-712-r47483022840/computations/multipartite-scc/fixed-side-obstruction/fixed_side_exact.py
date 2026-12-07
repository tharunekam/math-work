from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
b=[Q(7,16),Q(5,16),Q(4,16),Q(1,16)]
linear=[3*(1-x)**2+6*x*sum(b[i+1:])for i,x in enumerate(b)]
lam=(1+sum(c/(6*x)for c,x in zip(linear,b)))/sum(1/(6*x)for x in b)
a=[(lam-c)/(6*x)for c,x in zip(linear,b)]
assert sum(a)==1 and min(a)>0
value=sum(c*y+3*x*y*y for x,y,c in zip(b,a,linear))
assert all(6*x*y+c==lam for x,y,c in zip(b,a,linear))
# The difference from the stationary value on sum a=1 is precisely this positive diagonal square sum.
boundary_losses=[3*b[i]*a[i]*a[i] for i in range(4)]
directions=[1<<(4+i)for i in range(4)]+[15^(1<<j)for j in range(4)]
faces=list(combinations(range(8),3))
def admissible(face):
    for i in face:
        incident=sum(bool((directions[i]>>j&1)or(directions[j]>>i&1))for j in face if i!=j)
        outgoing=sum(directions[i]>>j&1 for j in face if i!=j)
        if not incident or outgoing>1:return False
    return True
allowed={f for f in faces if admissible(f)}
removed={(i,4+i,4+j)for i,j in combinations(range(4),2)}
assert len(removed)==6 and removed<=allowed
family=allowed-removed
bad_before=[q for q in combinations(range(8),4)if all(f in allowed for f in combinations(q,3))]
bad_after=[q for q in combinations(range(8),4)if all(f in family for f in combinations(q,3))]
assert len(bad_before)==6 and not bad_after
# Polynomial coefficient verification of F-min = sum 3 b_i(x_i-a_i)^2 + lambda(sum x_i-1).
assert all(-6*x*y+lam==c for x,y,c in zip(b,a,linear))
assert sum(3*x*y*y for x,y in zip(b,a))-lam == -value
record=dict(ordinary_allowed_faces=len(allowed),omitted_faces_count=6,ordinary_remaining_faces=len(family),unrepaired_tetrahedra=6,repaired_tetrahedra=0,t=1,left_directions=[[i]for i in range(4)],right_directions=[[i for i in range(4)if i!=j]for j in range(4)],right_masses=list(map(str,b)),left_total='1',unique_minimizing_left_masses=list(map(str,a)),omitted_faces=[[i,4+i,4+j]for i,j in combinations(range(4),2)],linear_coefficients=list(map(str,linear)),stationary_multiplier=str(lam),minimum_value=str(value),gap_above_target=str(value-1),positive_diagonal_square_coefficients=list(map(str,[3*x for x in b])),per_zero_boundary_gap_lower_bounds=list(map(str,boundary_losses)))
print(json.dumps(record,indent=2))
