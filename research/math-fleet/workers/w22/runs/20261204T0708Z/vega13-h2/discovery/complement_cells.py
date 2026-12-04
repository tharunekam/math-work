"""Exhaustive *syntactic* complement cells; LP results are discovery only.

For each independent core pair, the proved Mantel construction applies if
50*u >= 11*S and 2*(u + allowed_crown) >= S.  A weight outside the union
therefore belongs to one of these 2^5 closed linear complement cells.
All numerical feasibility/candidate findings still require exact certificates.
"""
from pathlib import Path
import json
import itertools
import numpy as np
from scipy.optimize import linprog
from analyze import m, pairs, allowed, optimal_endpoints

ROOT = Path(__file__).resolve().parent
rng = np.random.default_rng(128)
cells = []
for code, bits in enumerate(itertools.product([0, 1], repeat=5)):
    extra = []
    for k, ((i, j), mask, bit) in enumerate(zip(pairs, allowed, bits)):
        u = [int(z in [i, j]) for z in range(13)]
        if bit == 0:
            form = [11 - 50*a for a in u]
            name = f"pair_{i}_{j}_mass_at_most_11_50"
        else:
            form = [1 - 2*(a+b) for a,b in zip(u, m.mask_vector(mask))]
            name = f"pair_{i}_{j}_available_at_most_half"
        extra.append({"name": name, "coefficients": form})
    forms = m.BASE_FORMS + extra
    C = np.array([f["coefficients"] for f in forms], dtype=float)
    strict = np.array([int(i == 4 or 13 <= i <= 33 or i == 37)
                       for i in range(len(forms))], dtype=float)
    lp = linprog(np.r_[np.zeros(13), -1.0],
                 A_ub=np.c_[-C, strict], b_ub=np.zeros(len(C)),
                 A_eq=np.array([[1.0]*13+[0.0]]), b_eq=[1.0],
                 bounds=[(None,None)]*13+[(0,None)], method="highs")
    cell = {"code": code, "bits": bits, "extra_forms": extra,
            "lp_status": int(lp.status), "lp_message": lp.message}
    if lp.success:
        cell["strict_margin"] = float(lp.x[-1])
        cell["strict_feasible_numerically"] = bool(lp.x[-1] > 1e-8)
        cell["dual_inequalities"] = lp.ineqlin.marginals.tolist()
        cell["dual_normalization"] = lp.eqlin.marginals.tolist()
        points = [lp.x[:13]]
        for _ in range(20):
            pick = linprog(rng.normal(size=13), A_ub=-C, b_ub=np.zeros(len(C)),
                           A_eq=np.ones((1,13)), b_eq=[1.0],
                           bounds=[(None,None)]*13, method="highs")
            if pick.success:
                points.append(pick.x)
        weights = np.array(points)
        center = np.mean(weights, axis=0)
        weights = np.r_[center[None,:], weights]
        costs, masks, partials = optimal_endpoints(weights)
        cell["center"] = center.tolist()
        cell["candidate_endpoints"] = [{"mask":a,"partial_vertex":b}
                                       for a,b in sorted(set(zip(map(int,masks),map(int,partials))))]
        cell["sample_worst_cost"] = float(costs.max())
        cell["sample_count"] = len(weights)
    cells.append(cell)
    print(json.dumps({k:cell[k] for k in ["code","bits","lp_status",
          "strict_margin","sample_worst_cost"] if k in cell}), flush=True)
out = {"scope":"Exhaustive logical complement partition, with numerical LP discovery only.",
       "threshold":"11/50", "pairs":pairs, "allowed_crown_masks":allowed,
       "base_forms":m.BASE_FORMS, "cells":cells}
(ROOT / "complement-cells.json").write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({"cells":len(cells),"strict_feasible":sum(c.get("strict_feasible_numerically",False) for c in cells)}),flush=True)
