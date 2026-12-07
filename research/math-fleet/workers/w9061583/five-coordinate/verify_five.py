"""Replay the five-coordinate H4 certificate using exact integer arithmetic."""
import json
from pathlib import Path

certificate = json.loads((Path(__file__).with_name("five-gram.json")).read_text())
K, t, v, w, delta = (certificate[k] for k in ("K","t","v","w","delta"))
W, L, F, C, B = (certificate[k] for k in ("W","L","F","C","B"))
assert K > 0 and (len(W),len(L),len(F),len(C),len(B)) == (329,657,329,328,657)
assert all(len(row) == 5 for row in F)
slacks = []
for a, x in enumerate(F):
    for b in range(a+1):
        dot = sum(i*j for i,j in zip(x,F[b]))
        slacks.append(W[a-b]-t-L[a+b]+delta-dot)
assert min(slacks) >= 0

for weight, charge in zip(W[1:], C):
    n = (weight+K)//(2*K)
    assert -K <= 2*K*n-weight <= K
    assert charge == weight*n-K*n*n

def admissible(s,r):
    return (0 <= r <= min(7,s+1,657-s) and (s>328 or r>0) and
            (s%2==0 or r%2==0) and (s!=0 or r==1) and
            (s!=1 or r==2) and (s!=2 or r%2==1))

for s, bias in enumerate(B):
    values = [K*(6*r+7*(r%2)-r*r)+(L[s]-v)*r-w*(r%2)
              for r in range(8) if admissible(s,r)]
    assert bias == min(values)
quad, linear, constant = t-delta-5*K+v, -(W[0]+7*K-w), sum(B)-2*sum(C)
assert (quad,linear,constant) == (8399327,-32902248,-22686765049)
margin = quad*54*54+linear*54+constant
step = quad*(2*54+1)+linear
assert quad>0 and margin==28951091 and step>0
print(json.dumps({"dimension":5,"gram_pairs":len(slacks),"min_slack":min(slacks),
  "charge_centers":len(C),"sum_bias":sum(B),"sum_charge":sum(C),"margin_at_54":margin,
  "first_difference_at_54":step},sort_keys=True))
