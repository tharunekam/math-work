"""Minimize certificate size and validate the change by exact residue enumeration."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import ceil
from pathlib import Path
import warnings
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds, OptimizeWarning

directory = Path(__file__).resolve().parent
prefix = (2, 3, 5)
remaining = (7, 11, 13, 17, 19, 23, 29, 31)
# Previous feasible sizes in lexicographic profile order. These give finite
# search bounds. The exhaustive minimum checker does not require these data.
baseline_sizes = (43,72,15,109,150, 109,15,72,43,150, 49,150,150,49,40,
                  40,49,150,150,49, 150,43,72,15,109, 150,109,15,72,43)

def capacity(weights):
    caps = []
    for prime in remaining:
        masses = [0] * prime
        for site, weight in weights:
            masses[site % prime] += weight
        caps.append(max(masses))
    return caps

def solve(profile, baseline):
    sites = [site for site in range(1, 59) if
             all(site % p != r for p, r in zip(prefix, profile))]
    count = len(sites)
    objective = [1] * count + [0] * len(remaining)
    rows = [[-1] * count + [1] * len(remaining)]
    rhs = [-1]
    for j, p in enumerate(remaining):
        # Rows with the same set of sites have identical inequalities.
        masks = {tuple(int(s % p == r) for s in sites) for r in range(p)}
        for mask in sorted(masks):
            if any(mask):
                rows.append(list(mask) + [-int(i == j) for i in range(len(remaining))])
                rhs.append(0)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", (OptimizeWarning, RuntimeWarning))
        lp = linprog(objective, A_ub=rows, b_ub=rhs, bounds=(0,None),
                     method="highs", options={"threads":1})
        assert lp.success, (profile,lp.message)
        # Exact rational LP dual bound; a matching rounded lower bound proves
        # integer optimality without trusting the integer solver's optimality flag.
        dual = [Fraction(float(v)).limit_denominator(10**6) for v in lp.ineqlin.marginals]
        assert all(v <= 0 for v in dual)
        assert all(sum(v * a for v, a in zip(dual, col)) <= c for col, c in zip(zip(*rows),objective))
        lower = sum(v * b for v,b in zip(dual,rhs))
        result = milp(objective, integrality=np.ones(len(objective)), bounds=Bounds(0,baseline),
                      constraints=LinearConstraint(rows, -np.inf, rhs),
                      options={"mip_rel_gap":0.0,"threads":1})
    assert result.success, (profile, result.message)
    weights = [(s,int(round(v))) for s,v in zip(sites,result.x) if int(round(v)) != 0]
    assert all(1 <= s <= 58 and w > 0 for s,w in weights)
    assert all(all(s % p != r for p,r in zip(prefix,profile)) for s,w in weights)
    caps = capacity(weights)
    total = sum(v for s,v in weights)
    assert sum(caps) < total <= baseline
    return {"r":profile,"w":weights,"caps":caps,"total":total,"old":baseline,
            "exact_lp_lower":str(lower),"integer_optimum_proved_by_lp":ceil(lower)==total,
            "mip_lower":float(result.mip_dual_bound),"mip_nodes":int(result.mip_node_count),
            "exact_lp_dual":[[i,str(v)] for i,v in enumerate(dual) if v]}

if __name__=="__main__":
    records=[]
    for profile, baseline in zip(product(*map(range, prefix)), baseline_sizes, strict=True):
        row = solve(profile, baseline)
        records.append(row)
        print(tuple(row["r"]), row["old"], row["total"], row["exact_lp_lower"],
              row["mip_nodes"], flush=True)
    (directory/"minima.json").write_text(json.dumps(records,separators=(",",":"))+"\n")
    print("old",sum(r["old"] for r in records),max(r["old"] for r in records))
    print("new",sum(r["total"] for r in records),max(r["total"] for r in records))
    print("max site weight",max(w for r in records for s,w in r["w"]))
    print("LP closure",Counter(r["integer_optimum_proved_by_lp"] for r in records))
