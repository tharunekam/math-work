"""Read-only numerical exploration of the exact H2 linear constraint polytope.

The output guides certificate discovery. It is not a Lean proof of any target.
"""
from pathlib import Path
import datetime
import importlib.util
import json
import time

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import HalfspaceIntersection


ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("vega_model", ROOT / "model.py")
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)
C = np.array([f["coefficients"] for f in model.BASE_FORMS], dtype=float)
A = C[:, :12] - C[:, 12, None]
b = C[:, 12]
norms = np.linalg.norm(A, axis=1)
start = time.monotonic()
center = linprog(np.r_[np.zeros(12), -1.0],
                 A_ub=np.c_[-A, norms], b_ub=b,
                 bounds=[(None, None)] * 12 + [(0, None)], method="highs")
if not center.success:
    raise RuntimeError(center.message)
out = {"created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
       "scope": "Numerical polytope discovery only; not a proof or exact vertex enumeration.",
       "linear_form_count": len(C), "affine_dimension": 12,
       "chebyshev_radius": float(center.x[-1]),
       "center": list(center.x[:12]) + [float(1 - center.x[:12].sum())]}
print(json.dumps(out), flush=True)
(ROOT / "polytope-discovery.json").write_text(json.dumps(out, indent=2) + "\n")
hs = HalfspaceIntersection(np.c_[-A, -b], center.x[:12])
vertices = np.c_[hs.intersections, 1 - hs.intersections.sum(axis=1)]
out.update(vertex_count=len(vertices), elapsed_seconds=time.monotonic() - start,
           worst_constraint_residual=float(np.min(C @ vertices.T)),
           core_mass_range=[float(vertices[:, :5].sum(axis=1).min()),
                            float(vertices[:, :5].sum(axis=1).max())])
np.savez_compressed(ROOT / "polytope-vertices.npz", vertices=vertices)
(ROOT / "polytope-discovery.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps(out), flush=True)
