"""Refine six disjoint slices of each verified C00 predecessor and reconstruct their entire union."""
import argparse
from collections import deque
from fractions import Fraction
import hashlib
import json
import lzma
import os
from pathlib import Path
import signal
import tempfile
import time

import endpoint_frontier as ep

PARTS = 6
TRANSFER = "endpoint-c00-transfer.json"
RESULTS = ep.RESULTS.parent / "endpoint-c00-successor-results"
SOURCE_RUN = 47492099404
PREDECESSORS = {0: 145586928522, 1: 145586928466, 2: 145586928533, 3: 145586928484}


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def result_path(old, part):
    return RESULTS / f"from{old}-part{part}.json.xz"


def load_transfer(manifest_path, base, search_dir, require_live=True):
    manifest_raw = manifest_path.read_bytes()
    manifest = json.loads(manifest_raw)
    ep.require(manifest["schema"] == 1 and manifest["source_run"] == SOURCE_RUN and
               manifest["frozen_sha256"] == ep.FROZEN_SHA and manifest["parts_per_shard"] == PARTS and
               len(manifest["producers"]) == 4, "wrong transfer specification")
    if require_live:
        ep.require(manifest["kind"] == "quiescent-c00" and manifest["source_attempt"] >= 1,
                   "successor has no terminal predecessor attestation")
    prev = {}
    for k, record in enumerate(manifest["producers"]):
        ep.require(record["shard"] == k and record["job_id"] == PREDECESSORS[k],
                   "wrong predecessor job or ordering")
        if require_live:
            ep.require(record["job_status"] == "completed" and record["job_conclusion"] == "success" and
                       record["completed_at"] and record["artifact_sha256"] and record["artifact_id"] > 0,
                       "incoming job has not completed successfully")
        rel = Path(record["source_path"])
        normal = Path("endpoint-results") / ep.state_file(0, k).name
        alternate = Path("endpoint-c00-seeds") / f"producer{k}-{record['source_sha256']}.json.xz"
        ep.require(rel in (normal, alternate), "invalid predecessor file")
        raw = (search_dir / rel).read_bytes()
        ep.require(ep.digest(raw) == record["source_sha256"] and blob(raw) == record["source_blob"],
                   "incoming checkpoint bytes changed")
        state = json.loads(lzma.decompress(raw))
        ep.validate_partition(base, state, k)
        ep.require(len(state["pending"]) == record["open_leaves"] and
                   len(state["nodes"]) == record["nodes"] and
                   ep.digest(ep.encode(state["pending"])) == record["ordered_pending_sha256"],
                   "incoming frontier disagrees with its immutable receipt")
        prev[k] = state
    return ep.digest(manifest_raw), prev


def empty(previous, transfer_sha, old, part, sub=0, width=1):
    roots = previous[old]["pending"][part::PARTS][sub::width]
    inherited = previous[old]["retries"]
    return {"schema": 1, "transfer_sha256": transfer_sha, "old": old, "part": part,
            "roots_sha256": ep.digest(ep.encode(roots)), "nodes": {}, "pending": list(roots),
            "retries": {p: inherited[p] for p in roots if p in inherited}}


def path_context(base, pred, added, path):
    rows = list(base["base"])
    for i, bit in enumerate(path):
        prefix = path[:i]
        n = added.get(prefix) or pred["nodes"].get(prefix) or base["nodes"].get(prefix)
        ep.require(n and n["kind"] == "split" and bit in "01", "non-split ancestral path")
        mask = n["mask"]
        sign = 1 if bit == "1" else -1
        rows.append([sign * (2 * ((mask >> j) & 1) - 1) for j in range(13)])
    return rows


def verify_slice(base, previous, transfer_sha, old, part, state, sub=0, width=1):
    from endpoint_cone_arithmetic import dual, endpoint
    fresh = empty(previous, transfer_sha, old, part, sub, width)
    for k in ("schema", "transfer_sha256", "old", "part", "roots_sha256"):
        ep.require(state[k] == fresh[k], f"incorrect successor identity: {k}")
    seen, opened = set(), set()
    closed = policies = 0
    stack = [(p, path_context(base, previous[old], {}, p)) for p in fresh["pending"]]
    while stack:
        path, rows = stack.pop()
        if path not in state["nodes"]:
            opened.add(path)
            continue
        ep.require(path not in seen, "duplicate successor node")
        seen.add(path)
        n = state["nodes"][path]
        kind = n["kind"]
        if kind == "split":
            m = n["mask"]
            ep.require(type(m) is int and 0 < m < 8191, "invalid split")
            v = [2 * ((m >> j) & 1) - 1 for j in range(13)]
            stack.extend([(path + "0", rows + [[-z for z in v]]), (path + "1", rows + [v])])
            continue
        if kind == "empty":
            dual(rows, n["dual"], [-1] * 13)
        else:
            ep.require(kind == "endpoint_mixture", "unsupported leaf")
            for t in n["terms"]:
                ep.require(Fraction(t[-1]) >= 0, "negative certificate term")
                if t[0] == "square":
                    ep.require(len(t[1]) == 13 and all(type(x) is int for x in t[1]), "invalid square")
                elif t[0] != "density":
                    ep.require(type(t[0]) is int and type(t[1]) is int and 0 <= t[0] <= t[1] < len(rows),
                               "invalid constraint indices")
            policies += endpoint(rows, n)
        closed += 1
    ep.require(seen == state["nodes"].keys() and set(state["pending"]) == opened and
               len(state["pending"]) == len(opened), "overlap or lost successor path")
    ep.require(all(p in opened and type(n) is int and n > 0 for p,n in state["retries"].items()),
               "invalid retry state")
    return {"predecessor": old, "part": part, "initial_paths": len(fresh["pending"]),
            "committed_nodes": len(seen), "new_closed_leaves": closed, "verified_policies": policies,
            "open_leaves": len(opened), "slice_complete": not opened}


def aggregate(base, previous, transfer_sha, slices, directory):
    combined = {}
    reports = []
    for old in ep.SHARDS:
        initial = previous[old]
        nodes = dict(initial["nodes"])
        pending, retries = [], {}
        for part in range(PARTS):
            state = slices.get((old, part), empty(previous, transfer_sha, old, part))
            reports.append(verify_slice(base, previous, transfer_sha, old, part, state))
            ep.require(nodes.keys().isdisjoint(state["nodes"]), "overlapping successor certificates")
            nodes.update(state["nodes"])
            pending.extend(state["pending"])
            retries.update(state["retries"])
        combined[old] = dict(initial, nodes=nodes, pending=pending, retries=retries)
    # Original verifier revisits the frozen root, both signs of all old and new cuts, and every rational leaf.
    result = ep.replay(base, combined, directory)
    ep.require(result["open_leaves"] == sum(s["open_leaves"] for s in reports), "global open totals differ")
    result["successors"] = reports
    result["transfer_sha256"] = transfer_sha
    return result


def allocation(previous):
    """Split nonempty legacy ownership ranges across the fixed 24 scheduled runner indices."""
    counts = {(old, part): len(previous[old]["pending"][part::PARTS])
              for old in ep.SHARDS for part in range(PARTS)}
    widths = {key: 1 for key, count in counts.items() if count}
    desired = min(24, sum(counts.values()))
    while sum(widths.values()) < desired:
        eligible = [key for key, width in widths.items() if width < counts[key]]
        chosen = min(eligible, key=lambda key: (-Fraction(counts[key], widths[key]), key))
        widths[chosen] += 1
    return [(old, part, sub, width) for (old, part), width in sorted(widths.items())
            for sub in range(width)]


def slice_path(old, part, sub, width):
    if width == 1:
        return result_path(old, part)
    return RESULTS / f"from{old}-part{part}-stride{width}-offset{sub}.json.xz"


def restrict(parent, fresh):
    """Project a pre-existing ordinary checkpoint onto the exact assigned root set."""
    roots = set(fresh["pending"])
    def owned(path):
        return any(path[:i] in roots for i in range(len(path) + 1))
    return dict(fresh, nodes={p:n for p,n in parent["nodes"].items() if owned(p)},
                pending=[p for p in parent["pending"] if owned(p)],
                retries={p:n for p,n in parent["retries"].items() if owned(p)})


def read_checkpoint(head, path, output):
    raw = ep.load_at(head, path if head else output / path.name)
    return json.loads(lzma.decompress(raw)) if raw is not None else None


def stitch(base, previous, transfer, old, part, slices, incumbent=None):
    canonical = empty(previous, transfer, old, part)
    nodes, pending, retries = {}, [], {}
    width = len(slices)
    for sub, state in enumerate(slices):
        fresh = empty(previous, transfer, old, part, sub, width)
        if state is None:
            state = restrict(incumbent, fresh) if incumbent else fresh
        verify_slice(base, previous, transfer, old, part, state, sub, width)
        ep.require(nodes.keys().isdisjoint(state["nodes"]) and retries.keys().isdisjoint(state["retries"]),
                   "overlapping disjoint successor work")
        nodes.update(state["nodes"]); pending.extend(state["pending"]); retries.update(state["retries"])
    if incumbent:
        ep.require(all(nodes.get(p)==v for p,v in incumbent["nodes"].items()),
                   "a new canonical slice lost an accepted earlier node")
    result = dict(canonical,nodes=nodes,pending=pending,retries=retries)
    verify_slice(base, previous, transfer, old, part, result)
    return result


def register_stitched(args, base, previous, transfer, old, part, width):
    target = result_path(old, part)
    for attempt in range(8):
        head = ep.remote_head() if args.publish else None
        incumbent = read_checkpoint(head, target, args.output)
        pieces = [read_checkpoint(head, slice_path(old,part,j,width),args.output) for j in range(width)]
        merged = stitch(base,previous,transfer,old,part,pieces,incumbent)
        if incumbent and len(merged["nodes"]) == len(incumbent["nodes"]):
            return
        if not merged["nodes"]:
            return
        raw = lzma.compress(ep.encode(merged),preset=3)
        ep.atomic(args.output / target.name,raw)
        if not args.publish:
            return
        try:
            ep.publish(target,raw,ep.git_oid(head,target),f"0 (certified union of {width} offsets)",part,len(merged["nodes"]))
            return
        except ValueError as e:
            if "another writer advanced" not in str(e):
                raise
            # Another finished offset registered a valid larger view. Re-read it and all immutable inputs.
            time.sleep(min(4,1+attempt))
    raise RuntimeError("all offset records remain durable; canonical comparison-and-swap did not converge")


def registered_whole(head):
    if head is None:
        return None
    path = RESULTS.parent / "endpoint-c00-export" / "whole-cell-export.json"
    raw = ep.load_at(head,path)
    if raw is None:
        return None
    receipt = json.loads(raw)
    ep.require(receipt["cell"]==0 and receipt["whole_cell"] and receipt["open_leaves"]==0
               and len(receipt["source_packet_sha256"])==64 and bool(receipt["delivery"]),
               "invalid canonical whole-cell marker")
    return {"commit":head,"path":str(path),"source_sha256":receipt["source_packet_sha256"]}


def search(args, base, previous, transfer_sha):
    head = ep.remote_head() if args.publish else None
    whole = registered_whole(head)
    if whole:
        ep.atomic(args.output/"arithmetic-receipt.json",ep.encode({"reason":"a complete canonical C00 is registered","certificate":whole,
                                                                   "transfer_sha256":transfer_sha}))
        return
    from search_endpoints import Tree, np, prod, margin
    slots = allocation(previous)
    if args.index >= len(slots):
        ep.atomic(args.output / "arithmetic-receipt.json",ep.encode({"index":args.index,"assigned_roots":0,"transfer_sha256":transfer_sha}))
        return
    old, part, sub, width = slots[args.index]
    path = slice_path(old,part,sub,width)
    local = args.output / path.name
    prior_oid = ep.git_oid(head,path) if head else None
    fresh = empty(previous,transfer_sha,old,part,sub,width)
    state = read_checkpoint(head,path,args.output)
    if state is None:
        parent = read_checkpoint(head,result_path(old,part),args.output) if width>1 else None
        state = restrict(parent,fresh) if parent else fresh
    report = verify_slice(base,previous,transfer_sha,old,part,state,sub,width)
    ep.atomic(args.output/"ownership.json",ep.encode({"index":args.index,"predecessor":old,"part":part,
              "offset":sub,"stride":width,"roots_sha256":fresh["roots_sha256"],"initial_roots":len(fresh["pending"]),
              "assigned_runners":len(slots),"transfer_sha256":transfer_sha}))
    print("Initial successor proof:", json.dumps(report), flush=True)
    queue = deque(state["pending"])
    engine = Tree(0)
    engine.centers = 25
    engine.squares = engine.oneleg = True
    changed = False
    start = time.monotonic()
    next_save = start + min(args.interval, 75)
    stopping = False
    session = os.getenv("GITHUB_RUN_ID", "local") + "/" + os.getenv("GITHUB_RUN_ATTEMPT", "1")

    def stop(*_):
        nonlocal stopping
        stopping = True

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)

    def checkpoint():
        nonlocal prior_oid, changed, next_save, stopping
        state["pending"] = list(queue)
        receipt = verify_slice(base,previous,transfer_sha,old,part,state,sub,width)
        raw = lzma.compress(ep.encode(state), preset=3)
        ep.atomic(local, raw)
        receipt["transfer_sha256"] = transfer_sha
        receipt["compressed_sha256"] = ep.digest(raw)
        ep.atomic(args.output / "arithmetic-receipt.json", ep.encode(receipt))
        if args.publish and changed:
            prior_oid = ep.publish(path, raw, prior_oid, f"0 (predecessor {old})", part, len(state["nodes"]))
            if width>1 and sub==0:
                register_stitched(args,base,previous,transfer_sha,old,part,width)
        if args.publish and time.monotonic()>=next_save:
            whole=registered_whole(ep.remote_head())
            if whole:
                ep.atomic(args.output/"canonical-stop.json",ep.encode(whole))
                stopping=True
        changed = False
        next_save = time.monotonic() + args.interval
        print("Verified successor proof:", json.dumps(receipt), flush=True)

    checkpoint()
    next_save = start + min(75, args.interval)
    processed = 0
    while queue and not stopping and time.monotonic() < start + args.seconds and processed < args.max_steps:
        path_in_tree = queue[0]
        attempt = state["retries"].get(path_in_tree, 0)
        seed = f"{transfer_sha}/{old}/{part}/{path_in_tree}/{attempt}/{session}"
        engine.rng = np.random.default_rng(int.from_bytes(hashlib.sha256(seed.encode()).digest()[:8], "big"))
        rec, mask = engine.attempt(path_in_tree, np.array(path_context(base, previous[old], state["nodes"], path_in_tree), dtype=int))
        queue.popleft()
        if mask is not None:
            state["nodes"][path_in_tree] = {"kind": "split", "mask": int(mask)}
            queue.extend((path_in_tree + "0", path_in_tree + "1"))
        elif rec.get("kind") in {"empty", "endpoint_mixture"}:
            state["nodes"][path_in_tree] = rec
        else:
            state["retries"][path_in_tree] = attempt + 1
            queue.append(path_in_tree)
        if path_in_tree in state["nodes"]:
            changed = True
            state["retries"].pop(path_in_tree, None)
        processed += 1
        if processed % 12 == 0:
            prod.cache_clear()
            margin.cache_clear()
        if time.monotonic() >= next_save:
            checkpoint()
    checkpoint()
    if width > 1:
        register_stitched(args,base,previous,transfer_sha,old,part,width)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("search","aggregate"))
    p.add_argument("--index", choices=range(24), type=int, default=0)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--manifest", type=Path, default=ep.HERE / TRANSFER)
    p.add_argument("--seconds", type=int, default=9000)
    p.add_argument("--interval", type=int, default=600)
    p.add_argument("--max-steps", type=int, default=10**9)
    p.add_argument("--publish", action="store_true")
    a = p.parse_args()
    if a.publish:
        ep.require(os.getenv("GITHUB_REPOSITORY") == "tharunekam/math-work" and os.getenv("GITHUB_REF")==ep.WORKER_REF,
                   "unapproved publication ref")
    with tempfile.TemporaryDirectory() as t:
        directory = Path(t)
        ep.load_inputs(directory)
        base = ep.read_base(directory, 0)
        transfer_sha, previous = load_transfer(a.manifest, base, a.manifest.parent)
        if a.mode == "search":
            search(a, base, previous, transfer_sha)
        else:
            head = ep.remote_head() if a.publish else None
            slices = {}
            for old in ep.SHARDS:
                for part in range(PARTS):
                    target = result_path(old, part)
                    slots = [entry for entry in allocation(previous) if entry[:2] == (old,part)]
                    if len(slots)>1:
                        register_stitched(a,base,previous,transfer_sha,old,part,len(slots))
                        head = ep.remote_head() if a.publish else None
                    raw = ep.load_at(head, target) if head else ep.load_at(None, a.output / target.name)
                    if raw:
                        slices[old, part] = json.loads(lzma.decompress(raw))
            receipt = aggregate(base, previous, transfer_sha, slices, directory)
            receipt["branch_head"] = head
            ep.atomic(a.output / "global-replay.json", ep.encode(receipt))
            if receipt["whole_cell"]:
                with (directory / "replay-cell00.json").open("rb") as src, lzma.open(a.output/"cell00.json.xz","wb",preset=3) as dst:
                    import shutil
                    shutil.copyfileobj(src, dst)
            print("C00 whole:", receipt["whole_cell"], "unresolved:", receipt["open_leaves"], flush=True)


if __name__ == "__main__":
    main()
