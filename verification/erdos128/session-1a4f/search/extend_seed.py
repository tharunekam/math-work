"""Extend the original apex-deleted partition from 7/18 to 2/5.

Original RLT engine and partition: W9061604/W9061605, immutable inputs in
../inputs. This session changes the domain, reuses only the complementary
partition (not old certificate validity), and recertifies/refines each leaf.
Numerical optimizers propose witnesses; exact_rlt checks their rational
algebra. Independent check.py must accept the entire output before it is
called a rational certificate. This script does not produce a Lean verdict.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import sys
import time
import types

HERE = Path(__file__).resolve().parent
INPUTS = HERE.parent / "inputs"


def load_engine():
    source = INPUTS / "search.py"
    raw = source.read_text()
    marker = "out = tree_search(args.alpha, args.node_limit, exact_check=exact_rlt)"
    assert raw.count(marker) == 1
    module = types.ModuleType("d0_original_rlt")
    old_args = sys.argv
    sys.path.insert(0, str(INPUTS))
    sys.argv = [str(source), "--mask", "16383", "--heavy", "0,1,2,3,4,5,6,7",
                "--alpha", "2/5", "--order", "8,9", "--order", "8,11",
                "--order", "8,12", "--output", "unused.json"]
    try:
        exec(compile(raw.split(marker)[0], str(source), "exec"), module.__dict__)
    finally:
        sys.argv = old_args
        sys.path.pop(0)
    return module


def atomic_json(path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, separators=(",", ":")))
    tmp.replace(path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path, required=True)
    cli.add_argument("--cache", type=Path, required=True)
    cli.add_argument("--node-limit", type=int, default=5000)
    cli.add_argument("--max-depth", type=int, default=42)
    cli.add_argument("--seed-leaf", type=int, help="Work on one original conditional region.")
    cli.add_argument("--recertify-only", action="store_true")
    opts = cli.parse_args()
    opts.cache.mkdir(parents=True, exist_ok=True)
    opts.output.parent.mkdir(parents=True, exist_ok=True)
    mod = load_engine()
    np, F, n, B, A = mod.np, mod.F, mod.n, mod.B, mod.A
    eye = np.eye(n, dtype=int)
    seed_raw = gzip.decompress((INPUTS / "alpha-7-18.json.gz").read_bytes())
    assert hashlib.sha256(seed_raw).hexdigest() == "d3afdb10d42d63e2cf24b5387697ef7cf86dfcceb37f1a32577a4c2f4506b1e4"
    seed = json.loads(seed_raw)
    assert seed["alpha"] == "7/18"
    assert seed["orientation"] == [[8, 9], [8, 11], [8, 12]]
    e = mod.Engine(F(2, 5))
    for u, v in seed["orientation"]:
        e.add(eye[u] - eye[v], F(0))
    stats = dict(attempted=0, certified=0, inherited_regions=0, refined=0, open=0)
    started = time.monotonic()
    regions = []

    def collect(node, path, rows):
        if node[0] == "r":
            regions.append((path, rows))
        else:
            assert node[0] == "b" and len(node) == 5
            _, row, bound, left, right = node
            collect(left, path + "0", rows + [(row, bound)])
            collect(right, path + "1", rows + [([-x for x in row], str(-F(bound)))])
    collect(seed["tree"], "", [])
    assert len(regions) == 172

    def event(kind, **data):
        row = dict(kind=kind, elapsed=round(time.monotonic() - started, 3), **data)
        print(json.dumps(row, separators=(",", ":")), flush=True)
        with (opts.cache / "events.jsonl").open("a") as f:
            f.write(json.dumps(row, separators=(",", ":")) + "\n")

    def cache_context(path):
        return dict(path=path, alpha="2/5", n=n,
                    rows=[[[int(x) for x in a], str(F(b))] for a, b in e.bounds])

    def refine(path, depth):
        context = cache_context(path)
        key = hashlib.sha256(json.dumps(context, sort_keys=True).encode()).hexdigest()
        cp = opts.cache / (key + ".json")
        if cp.exists():
            cached = json.loads(cp.read_text())
            assert cached["context"] == context
            if cached["result"][0] == "r":
                stats["certified"] += 1
                return cached["result"]
        if stats["attempted"] >= opts.node_limit or depth > opts.max_depth:
            stats["open"] += 1
            return ["open", "budget", path]
        stats["attempted"] += 1
        t0 = time.monotonic()
        lo = [e.opt(a) for a in eye]
        hi = [e.opt(-a) for a in eye]
        if any(z is None for z in lo + hi):
            # A floating infeasibility is not an exact proof. Keep the region.
            stats["open"] += 1
            event("unverified_infeasibility", path=path)
            return ["open", "unverified_infeasibility", path]
        xs = np.array([v[1] for v in lo + hi])
        projection = mod.rlt(e, xs, 220)
        cert = None
        if projection is not None and projection[0] < 0.040000003:
            cert = mod.exact_rlt(e, projection)
        if cert is not None:
            result = ["r", cert]
            atomic_json(cp, dict(context=context, result=result))
            stats["certified"] += 1
            event("certified", path=path, upper=projection[0],
                  halves=len(cert[1]), products=len(cert[0]),
                  seconds=round(time.monotonic() - t0, 3), stats=stats.copy())
            return result
        if opts.recertify_only:
            stats["open"] += 1
            event("needs_refinement", path=path,
                  upper=None if projection is None else projection[0])
            return ["open", "needs_refinement", path]
        low_bounds = np.array([z[0] for z in lo])
        upper_bounds = -np.array([z[0] for z in hi])
        if projection is None:
            sums = B @ xs.T
            cm = 1 - B
            cutloss = ((B @ A) * B).sum(axis=1) + ((cm @ A) * cm).sum(axis=1)
            possible = ((sums.min(axis=1) < .5 - 1e-7) &
                        (sums.max(axis=1) > .5 + 1e-7) &
                        (np.arange(len(B)) < len(B) - 1 - np.arange(len(B))))
            rank = np.flatnonzero(possible)
            if len(rank):
                fraction = np.mean(sums[rank] > .5, axis=1)
                score = cutloss[rank] + 3 * np.abs(fraction - .5) + 8 * np.abs(sums[rank].mean(axis=1) - .5)
                cand, rhs = B[rank[np.argmin(score)]], F(1, 2)
            else:
                cand = eye[np.argmax(upper_bounds - low_bounds)]
                rhs = mod.frac((max(xs @ cand) + min(xs @ cand)) / 2)
        else:
            _, _, _, z = projection
            ii, jj = np.triu_indices(n)
            Y = np.zeros((n, n))
            Y[ii, jj] = z.x[:-1]
            Y[jj, ii] = Y[ii, jj]
            mean = Y.sum(axis=1)
            vals = B * mean
            adj = vals @ A
            rem = .5 - vals.sum(axis=1)
            en = np.where((rem[:, None] > -1e-7) &
                          (rem[:, None] < mean[None, :] + 1e-7) & (B == 0),
                          (vals * adj).sum(axis=1)[:, None] + 2 * rem[:, None] * adj,
                          np.inf)
            split = None
            for k in np.argsort(en, axis=None)[:20]:
                mask, p = np.unravel_index(k, en.shape)
                for a in (B[mask], B[mask] + eye[p]):
                    low, high = e.opt(a)[0], -e.opt(-a)[0]
                    if (low < .5 - 1e-5 and high > .5 + 1e-5 and
                            .5 - low > .08 * (high - low) and high - .5 > .08 * (high - low)):
                        split = (a, F(1, 2))
                        break
                if split is not None:
                    break
            if split is not None:
                cand, rhs = split
            else:
                variance = np.diag(Y) - mean ** 2
                k = int(np.argmax(variance))
                if upper_bounds[k] - low_bounds[k] < 1e-7:
                    k = int(np.argmax(upper_bounds - low_bounds))
                cand = eye[k]
                mid = mean[k]
                if min(mid - low_bounds[k], upper_bounds[k] - mid) < .1 * (upper_bounds[k] - low_bounds[k]):
                    mid = (upper_bounds[k] + low_bounds[k]) / 2
                rhs = mod.frac(mid)
        event("split", path=path, upper=None if projection is None else projection[0],
              row=[int(x) for x in cand], bound=str(rhs))
        stats["refined"] += 1
        e.add(cand, rhs)
        left = refine(path + "0", depth + 1)
        e.pop()
        e.add(-cand, -rhs)
        right = refine(path + "1", depth + 1)
        e.pop()
        result = ["b", [int(x) for x in cand], str(rhs), left, right]
        atomic_json(cp, dict(context=context, result=result))
        return result

    selected = list(enumerate(regions))
    if opts.seed_leaf is not None:
        assert 0 <= opts.seed_leaf < len(regions)
        selected = [(opts.seed_leaf, regions[opts.seed_leaf])]
    results = {}
    for index, (path, rows) in selected:
        for row, bound in rows:
            e.add(np.array(row, dtype=int), F(bound))
        stats["inherited_regions"] += 1
        event("start_region", index=index, path=path, depth=len(rows))
        result = refine(path, len(rows))
        results[path] = result
        atomic_json(opts.cache / ("region-" + str(index).zfill(3) + ".json"),
                    dict(index=index, path=path, alpha="2/5", rows=rows, result=result))
        for _ in rows:
            e.pop()
        event("end_region", index=index, stats=stats.copy())

    def splice(node, path):
        if node[0] == "r":
            return results.get(path, ["open", "not_selected", path])
        return ["b", node[1], node[2], splice(node[3], path + "0"), splice(node[4], path + "1")]
    packet = dict(alpha="2/5", orientation=seed["orientation"], tree=splice(seed["tree"], ""))
    atomic_json(opts.output, packet)
    event("finished", stats=stats, output=str(opts.output),
          sha256=hashlib.sha256(opts.output.read_bytes()).hexdigest(),
          status="FULL_RATIONAL_CANDIDATE" if stats["open"] == 0 and opts.seed_leaf is None else "PARTIAL_CONDITIONAL")


if __name__ == "__main__":
    main()
