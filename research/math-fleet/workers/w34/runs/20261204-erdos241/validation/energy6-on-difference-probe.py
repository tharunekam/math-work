from collections import Counter
from itertools import combinations_with_replacement
import json

def stats(A):
    A=sorted(A);m=len(A)
    tri=[sum(t) for t in combinations_with_replacement(A,3)]
    assert len(set(tri))==len(tri)
    D=Counter(a-b for a in A for b in A)
    pairs=Counter(a+b for a in A for b in A)
    r4=Counter()
    for s,c in pairs.items():
        for t,d in pairs.items(): r4[s-t]+=c*d
    energies={d:sum(c*r4[e+d] for e,c in D.items()) for d in D if d}
    peak=max(energies.values())
    expected=2*m**3+6*m*m-17*m+10
    assert peak<=expected
    shifts=[d for d,v in energies.items() if v==peak]
    return {"m":m,"max_E6_on_nonzero_D":peak,"ratio_to_m_cubed":peak/m**3,
            "proposed_upper_m_cubed_gap":peak-m**3,
            "derived_formula_bound_tested_here":expected,
            "peak_shift_count":len(shifts),"smallest_absolute_peak_shift":min(map(abs,shifts))}
out=[]
for k in (2,3,4,6,8,12,16,20):
    B=10*k;M=B**(k+1)
    A=[x for i in range(1,k+1) for x in (B**i,M+i-B**i)]
    out.append({"family":"complementary_pair_AP","k":k,**stats(A)})
for k in (3,4,6,8,12,16):
    B=20*k;C=B**(k+1)
    y=[0]+[B**j for j in range(1,k)]+[-k]
    z=[C-y[i-1]-y[i]-(i-1) for i in range(1,k+1)]
    out.append({"family":"isolated_edges","k":k,**stats(y+z)})
print(json.dumps({"scope":"exact finite diagnostics for a new E6-on-D hypothesis; not an infinite proof","results":out},indent=2))
