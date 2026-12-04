"""Numerical exploration only; all proof obligations remain in Lean."""
from pathlib import Path
import importlib.util
import json
import time
import numpy as np

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("vega_model", ROOT / "model.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
F = np.array([m.mask_vector(k) for k in range(8192)], dtype=float)
edges = [(i, j) for i in range(13) for j in range(i + 1, 13) if m.adj(i, j)]
E = np.array([[int(k >> i & 1 and k >> j & 1) for i, j in edges]
              for k in range(8192)], dtype=float)
pairs = [(i, j) for i in range(5) for j in range(i + 1, 5) if not m.adj(i, j)]
allowed = [sum(1 << k for k in range(5, 13) if not m.adj(i, k) and not m.adj(j, k))
           for i, j in pairs]

def optimal_endpoints(weights):
    costs, masks, partials = [], [], []
    for start in range(0, len(weights), 64):
        w = weights[start:start + 64].T
        sums = F @ w
        q = 2 * E @ np.array([w[i] * w[j] for i, j in edges])
        remaining = .5 - sums
        best = np.full(w.shape[1], np.inf)
        bestmask = np.zeros(w.shape[1], dtype=int)
        bestpartial = np.zeros(w.shape[1], dtype=int)
        for j in range(13):
            ns = sums[np.arange(8192) & m.NEIGHBOR_MASKS[j]]
            feasible = (remaining >= -1e-10) & (remaining <= w[j] + 1e-10)
            feasible &= (F[:, j] == 0)[:, None]
            cq = np.where(feasible, q + 2 * remaining * ns, np.inf)
            ids = np.argmin(cq, axis=0)
            vals = cq[ids, np.arange(w.shape[1])]
            improve = vals < best
            best[improve] = vals[improve]
            bestmask[improve] = ids[improve]
            bestpartial[improve] = j
        costs.extend(best); masks.extend(bestmask); partials.extend(bestpartial)
    return np.array(costs), np.array(masks), np.array(partials)

def broad_pair_cover(w):
    u = np.array([w[:, i] + w[:, j] for i, j in pairs]).T
    aw = w @ np.array([m.mask_vector(k) for k in allowed]).T
    feasible = (u + aw >= .5 - 1e-10)
    return np.any(feasible & (u >= .5 - np.sqrt(.08) - 1e-10), axis=1)

if __name__ == "__main__":
    started = time.monotonic()
    vertices = np.load(ROOT / "polytope-vertices.npz")["vertices"]
    rng = np.random.default_rng(20261204)
    selected = rng.integers(0, len(vertices), (2000, 5))
    coeff = rng.dirichlet(np.ones(5), 2000)
    samples = np.einsum("ab,abc->ac", coeff, vertices[selected])
    w = np.r_[vertices, samples]
    density = np.einsum("bi,ij,bj->b", w, np.array(m.ADJ), w)
    covered = broad_pair_cover(w)
    costs, masks, partials = optimal_endpoints(w)
    order = np.argsort(-costs)
    difficult = [int(i) for i in order if density[i] >= .16 - 1e-10 and not covered[i]]
    report = {"scope": "Numerical discovery only; not a proof, exhaustive cover, or counterexample.",
              "vertices": len(vertices), "samples": len(samples),
              "broad_pair_covered": int(covered.sum()),
              "dense_uncovered_count": len(difficult),
              "max_min_endpoint_cost": float(costs.max()),
              "worst_cases": [{"index": i, "weights": w[i].tolist(), "density": float(density[i]),
                               "minimum_ordered_cost": float(costs[i]), "mask": int(masks[i]),
                               "partial_vertex": int(partials[i])} for i in difficult[:30]],
              "elapsed_seconds": time.monotonic() - started}
    (ROOT / "endpoint-discovery.json").write_text(json.dumps(report, indent=2) + "\n")
    np.savez_compressed(ROOT / "endpoint-discovery.npz", weights=w, density=density,
                        covered=covered, costs=costs, masks=masks, partials=partials)
    print(json.dumps({k: v for k, v in report.items() if k != "worst_cases"}), flush=True)
    print(json.dumps(report["worst_cases"][:5]), flush=True)
