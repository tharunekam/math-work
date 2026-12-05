"""Reproduce the finite part without using the Lean certificate rows."""
import json
from pathlib import Path

here=Path(__file__).resolve().parent
limit=3403
reachable=set()
augmented=set()
for n in range(86):
    full=n*(n-1)//2
    for a in range(n//4+1):
        for b in range((n-4*a)//6+1):
            k=full-3*a-8*b
            if k<=limit:
                reachable.add(k)
            for t in range((n-4*a-6*b)//3+1):
                if k-2*t<=limit:
                    augmented.add(k-2*t)

def least(n,k):
    r=n*(n-1)//2-k
    if r<0:
        return False
    a=3*r%8
    b=(r-3*a)//8
    return b>=0 and 3*a+8*b==r and 4*a+6*b<=n

gaps=sorted(set(range(limit+1))-reachable)
targets=sorted({k+h for k in gaps for h in (1,2)})
orders=[next((n for n in range(86) if least(n,k)),86) for k in range(limit+1)]
assert all((order<86)==(k in reachable) for k,order in enumerate(orders))
assert len(gaps)==226 and max(gaps)==3147 and len(targets)==432
extra=sorted(set(range(limit+1))-augmented)
assert extra==[2,5,9,14,27,29,46,90,119]
small=[(c,m) for c in range(4,3151) for m in targets if m<c and
       all(m-h not in gaps or c-h in gaps for h in (1,2))]
assert len(small)==43828 and sum(c>10 for c,m in small)==43815
res={'ceiling':limit,'order_bound_exclusive':86,'internal_gaps':gaps,'shifted_targets':targets,
     'first_representing_order_or_86':orders,'augmented_gaps':extra,
     'residual_pairs':len(small),'residual_pairs_c_gt_10':sum(c>10 for c,m in small)}
assert res==json.loads((here/'finite-layouts.json').read_bytes())
print('Verified 3,404 exact finite membership decisions, 226 internal gaps, 432 targets and 43,828 finite exceptions to the two shifts.')
