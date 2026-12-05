"""Prove selected W22 leaf cones under the canonical H1 guard, preserving incoming rows."""
import argparse
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
from concurrent.futures.process import BrokenProcessPool
import hashlib
import json
import lzma
import multiprocessing
import os
from pathlib import Path
import signal
import sys
import tarfile
import tempfile
import time

import endpoint_frontier as ep

TARGETS = ((0, 3), (0, 4), (0, 2787), (0, 2833), (0, 2834), (4, 9), (4, 10), (8, 6), (8, 13), (8, 14))
CORPUS = Path("research/math-fleet/workers/w22/runs/20261204T0708Z/vega13-h2/search-checkpoints/vega13-pareto-20261204T102409Z.tar.gz")
CORPUS_SHA = "4f9cdbb09c675df19368be999adef73d2e037d366e01706062cca109d9a9cc6d"
SOURCES = {0: "ed5ddd47a1abdefb8fc8e0f79b4b714c158bb6a3101c0e89b47396ad815cd6b0",
           4: "348b201ca157e7a9744cac633127b5c57c13783d96c0d13029e6e446a155cd73",
           8: "ecb9ca04494b3f8a9dbe4b39736eb99764c786094d1d55421d0b7751fc486ff1"}
OUT = ep.RESULTS.parent / "endpoint-cone-results"


def cone(corpus, cell, wanted):
    from verify_endpoints import getbase
    ep.require((cell, wanted) in TARGETS and ep.digest(corpus.read_bytes()) == CORPUS_SHA, "wrong W22 corpus or cone")
    with tarfile.open(corpus) as archive:
        raw = archive.extractfile(f"vega13-pareto-20261204T102409Z/cells/{cell:02}/source.json").read()
    ep.require(ep.digest(raw) == SOURCES[cell], "wrong W22 cell packet")
    original = json.loads(raw)
    branches = {n["id"]: n for n in original["nodes"]}
    found = []

    def walk(i, rows, path):
        n = branches[i]
        if i == wanted:
            ep.require(n["kind"] != "split", "expected an original leaf")
            found.append((rows + [[1] * 13], path))
        elif n["kind"] == "split":
            for side, s in (("nonnegative", 1), ("negative", -1)):
                form = [s * x for x in n["coefficients"]]
                extend = form not in rows[38:]
                step = {"from": i, "to": n[side], "side": side, "row": form, "appended": extend}
                walk(n[side], rows + [form] if extend else rows, path + [step])
    walk(original["root"], getbase(cell), [])
    ep.require(len(found) == 1, "original path is ambiguous or absent")
    return found[0]


def split(mask):
    ep.require(type(mask) is int and 0 < mask < 8191, "invalid threshold mask")
    return [2 * ((mask >> i) & 1) - 1 for i in range(13)]


def context(state, path):
    rows = state["base"].copy()
    for i, bit in enumerate(path):
        parent = state["nodes"][path[:i]]
        ep.require(parent["kind"] == "split" and bit in "01", "invalid endpoint path")
        v = split(parent["mask"])
        rows.append(v if bit == "1" else [-x for x in v])
    return rows


def inspect(state, cell, node, rows, route):
    from endpoint_cone_arithmetic import dual, endpoint
    ep.require(state["cell"] == cell and state["node"] == node and state["base"] == rows
               and state["prior_sha256"] == SOURCES[cell], "wrong original cone or row order")
    ep.require(state.get("original_path", route) == route, "wrong inherited W22 path")
    seen = set()
    open_paths = set()
    kinds = Counter()
    policies = 0
    stack = [("", rows)]
    nodes = state["nodes"]
    while stack:
        p, ctx = stack.pop()
        if p not in nodes:
            open_paths.add(p)
            continue
        rec = nodes[p]
        seen.add(p)
        kind = rec.get("kind")
        kinds[kind] += 1
        if kind == "split":
            v = split(rec["mask"])
            stack.extend([(p + "0", ctx + [[-x for x in v]]), (p + "1", ctx + [v])])
        elif kind == "empty":
            dual(ctx, rec["dual"], [-1] * 13)
        else:
            ep.require(kind == "endpoint_mixture", "unknown leaf")
            for t in rec["terms"]:
                if t[0] == "square":
                    ep.require(len(t[1]) == 13 and all(type(v) is int for v in t[1]), "invalid square")
                elif t[0] != "density":
                    ep.require(type(t[0]) is int and type(t[1]) is int and 0 <= t[0] <= t[1] < len(ctx),
                               "invalid product reference")
            policies += endpoint(ctx, rec)
    pending = state["pending"]
    ep.require(seen == nodes.keys() and len(pending) == len(set(pending)) and set(pending) == open_paths,
               "lost subtree branch or unreachable certificate")
    ep.require(all(p in open_paths and type(n) is int and n > 0 for p, n in state.get("retries", {}).items()),
               "invalid retry counter")
    return {"cell": cell, "w22_node": node, "w22_source_sha256": SOURCES[cell],
            "incoming_rows_sha256": ep.digest(ep.encode(rows)), "original_path": route,
            "closed_endpoint_leaves": kinds["endpoint_mixture"], "empty_leaves": kinds["empty"],
            "threshold_splits": kinds["split"], "verified_policies": policies, "remaining_paths": len(pending),
            "exact_coefficient_equalities": 91 * kinds["endpoint_mixture"], "complete_original_cone": not pending}


def init_worker(directory):
    sys.path.insert(0, directory)
    from scipy import optimize
    import warnings
    native = optimize.linprog

    def serial(*args, **kwargs):
        kwargs["options"] = {**kwargs.get("options", {}), "threads": 1, "parallel": False}
        return native(*args, **kwargs)
    optimize.linprog = serial
    warnings.filterwarnings("ignore", category=optimize.OptimizeWarning, message="Unrecognized options detected:.*")


def attempt(task):
    from search_endpoints import Tree, np, prod, margin
    cell, node, path, rows, tries, session, centers = task
    engine = Tree(cell)
    engine.oneleg = engine.squares = True
    engine.centers = centers
    key = f"{SOURCES[cell]}/{node}/{path}/{tries}/{session}/{centers}"
    engine.rng = np.random.default_rng(int.from_bytes(hashlib.sha256(key.encode()).digest()[:8], "big"))
    rec, mask = engine.attempt(path, np.array(rows, dtype=int))
    prod.cache_clear()
    margin.cache_clear()
    if mask is not None:
        return {"kind": "split", "mask": int(mask)}
    return rec if rec.get("kind") in {"empty", "endpoint_mixture"} else None


class SearchPool:
    """Retry an interrupted discovery batch without consuming its pending paths."""

    def __init__(self, workers, directory):
        self.workers = workers
        self.directory = str(directory)
        self.limit = 100
        self.pool = None

    def close(self):
        if self.pool is not None:
            self.pool.shutdown(wait=True, cancel_futures=True)
            self.pool = None

    def evaluate(self, tasks):
        for _ in range(4):
            if self.pool is None:
                self.pool = ProcessPoolExecutor(max_workers=self.workers,
                                                mp_context=multiprocessing.get_context("spawn"),
                                                initializer=init_worker, initargs=(self.directory,),
                                                max_tasks_per_child=18)
            clipped = [(*t[:-1], min(t[-1], self.limit)) for t in tasks]
            try:
                return list(self.pool.map(attempt, clipped))
            except BrokenProcessPool:
                self.close()
                if self.workers > 1:
                    self.workers = 1
                    self.limit = min(self.limit, 25)
                else:
                    self.limit = 16 if self.limit > 16 else 12
                print(f"Retrying saved paths with {self.workers} solver and {self.limit} centers", flush=True)
        # The caller retains these paths in the unresolved queue.
        return [None] * len(tasks)


def run(args, directory):
    cell, node = args.cell, args.node
    rows, route = cone(args.corpus, cell, node)
    path = OUT / f"C{cell:02}" / f"node{node}.json.xz"
    local = args.output / path.name
    head = ep.remote_head() if args.publish else None
    original = ep.load_at(head, path) if head else (local.read_bytes() if local.exists() else None)
    prior = ep.git_oid(head, path) if head else None
    seeds = json.loads((ep.HERE / "endpoint_cone_seeds.json").read_bytes())
    state = json.loads(lzma.decompress(original)) if original else next(s for s in seeds if (s["cell"], s["node"]) == (cell, node))
    state["original_path"] = state.get("original_path", route)
    state.setdefault("retries", {})
    result = inspect(state, cell, node, rows, route)
    print("Verified initial cone:", json.dumps(result), flush=True)
    queue = deque(state["pending"])
    dirty = False
    next_save = time.monotonic() + min(args.interval, 60)
    deadline = time.monotonic() + args.seconds
    stop = False
    session = os.getenv("GITHUB_RUN_ID", "local") + ":" + os.getenv("GITHUB_RUN_ATTEMPT", "1")

    def finish(*_):
        nonlocal stop
        stop = True

    signal.signal(signal.SIGTERM, finish)
    signal.signal(signal.SIGINT, finish)

    def save():
        nonlocal dirty, prior, next_save
        state["pending"] = list(queue)
        current = inspect(state, cell, node, rows, route)
        raw = lzma.compress(ep.encode(state), preset=3)
        ep.atomic(local, raw)
        current["compressed_sha256"] = ep.digest(raw)
        ep.atomic(args.output / "arithmetic-receipt.json", ep.encode(current))
        if args.publish and dirty:
            label = f"{cell} (W22 original cone {node})"
            prior = ep.publish(path, raw, prior, label, 0, len(state["nodes"]))
        print("Verified cone checkpoint:", json.dumps(current), flush=True)
        next_save = time.monotonic() + args.interval
        dirty = False

    def task(p, centers=args.centers):
        return (cell, node, p, context(state, p), state["retries"].get(p, 0), session, centers)

    save()
    # A direct root certificate also closes every previously recorded split below it.
    pool = SearchPool(args.workers, directory)
    try:
        if queue and not original and args.max_steps:
            for rec in pool.evaluate([task("", 25), task("", 32)]):
                if rec and rec["kind"] in {"empty", "endpoint_mixture"}:
                    state["nodes"] = {"": rec}
                    state["retries"] = {}
                    queue.clear()
                    dirty = True
                    save()
                    return
        processed = 0
        while queue and not stop and time.monotonic() < deadline and processed < args.max_steps:
            paths = list(queue)[:min(args.workers, args.max_steps - processed)]
            # Futures complete before the queue is changed. Interruptions preserve both pending branches.
            records = pool.evaluate([task(p) for p in paths])
            for p, rec in zip(paths, records):
                assert queue.popleft() == p
                if rec is None:
                    state["retries"][p] = state["retries"].get(p, 0) + 1
                    queue.append(p)
                    continue
                state["nodes"][p] = rec
                state["retries"].pop(p, None)
                if rec["kind"] == "split":
                    queue.extend((p + "0", p + "1"))
                dirty = True
            processed += len(paths)
            if time.monotonic() >= next_save or not queue:
                save()
    finally:
        pool.close()
    save()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cell", type=int)
    p.add_argument("node", type=int)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--corpus", type=Path, default=CORPUS)
    p.add_argument("--seconds", type=int, default=9000)
    p.add_argument("--interval", type=int, default=450)
    p.add_argument("--max-steps", type=int, default=10**9)
    p.add_argument("--workers", type=int, choices=(1, 2), default=2)
    p.add_argument("--centers", type=int, default=25)
    p.add_argument("--publish", action="store_true")
    args = p.parse_args()
    if args.publish:
        ep.require(os.getenv("GITHUB_REPOSITORY") == "tharunekam/math-work" and
                   os.getenv("GITHUB_REF") == ep.WORKER_REF, "wrong publication repository or branch")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        ep.load_inputs(directory)
        run(args, directory)


if __name__ == "__main__":
    main()
