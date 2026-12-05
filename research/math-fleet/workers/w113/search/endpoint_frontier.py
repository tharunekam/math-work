"""Resume disjoint H1 endpoint frontiers and replay their union over the exact rationals."""
import argparse
import collections
import hashlib
import json
import lzma
import os
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "endpoint-base-065437.tar.xz"
FROZEN_SHA = "6d3ad8b9628951a53b00999cd7714c4299ee3cd04bcba820a48c0607be7b8036"
WORKER_REF = "refs/heads/research/math-fleet/w113"
RESULTS = Path("research/math-fleet/workers/w113/search/endpoint-results")
CELLS = (0, 4, 8, 12)
SHARDS = range(4)
KINDS = {"split", "empty", "endpoint_mixture"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()


def atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_bytes(data)
    temporary.replace(path)


def load_inputs(directory):
    require(sys.flags.optimize == 0, "exact replay requires enabled assertions")
    require(digest(ARCHIVE.read_bytes()) == FROZEN_SHA, "wrong frozen archive")
    with tarfile.open(ARCHIVE) as archive:
        archive.extractall(directory, filter="data")
    manifest = json.loads((directory / "manifest.json").read_bytes())
    for name, sha in manifest["inputs"].items():
        require(digest((directory / name).read_bytes()) == sha, f"input changed: {name}")
    sys.path.insert(0, str(directory))
    return manifest


def read_base(directory, cell):
    from verify_endpoints import getbase
    base = json.loads((directory / f"endpoints-cell{cell:02}.json").read_bytes())
    require(base["cell"] == cell and base["base"] == getbase(cell), "wrong closed cell")
    pending = base["pending"]
    require(len(set(pending)) == len(pending), "duplicate frozen pending root")
    return base


def state_file(cell, shard):
    return RESULTS / f"cell{cell:02}-shard{shard}.json.xz"


def blank(base, shard):
    roots = base["pending"][shard::4]
    return {"schema": 1, "archive": FROZEN_SHA, "cell": base["cell"], "shard": shard,
            "roots_sha256": digest(encode(roots)), "nodes": {}, "pending": list(roots), "retries": {}}


def validate_partition(base, delta, shard):
    expected = blank(base, shard)
    for key in ("schema", "archive", "cell", "shard", "roots_sha256"):
        require(delta[key] == expected[key], f"wrong delta {key}")
    nodes = delta["nodes"]
    pending = delta["pending"]
    require(len(pending) == len(set(pending)), "duplicate open leaf")
    seen, needed = set(), set()
    stack = expected["pending"]
    while stack:
        path = stack.pop()
        if path not in nodes:
            needed.add(path)
            continue
        node = nodes[path]
        require(path not in seen and node.get("kind") in KINDS, f"invalid node {path}")
        seen.add(path)
        if node["kind"] == "split":
            require(type(node["mask"]) is int and 0 < node["mask"] < 8191, "invalid mask")
            stack.extend((path + "0", path + "1"))
    require(seen == set(nodes) and needed == set(pending), "unreachable node or lost open path")
    require(all(p in needed and type(n) is int and n > 0 for p, n in delta["retries"].items()),
            "invalid retry state")


def replay(base, deltas, directory):
    """Frozen exact verifier walks both children of every split, including absent shards."""
    from verify_endpoints import check
    nodes = dict(base["nodes"])
    pending = []
    details = []
    for shard in SHARDS:
        delta = deltas.get(shard, blank(base, shard))
        validate_partition(base, delta, shard)
        require(nodes.keys().isdisjoint(delta["nodes"]), "overlapping work")
        nodes.update(delta["nodes"])
        pending.extend(delta["pending"])
        details.append({"shard": shard, "assigned_roots": len(base["pending"][shard::4]),
                        "new_nodes": len(delta["nodes"]), "remaining_leaves": len(delta["pending"]),
                        "new_closed_leaves": sum(n["kind"] != "split" for n in delta["nodes"].values())})
    packet = {"base": base["base"], "cell": base["cell"], "nodes": nodes, "pending": pending}
    path = directory / f"replay-cell{base['cell']:02}.json"
    path.write_bytes(encode(packet))
    result = check(path)
    require(result["open_leaves"] == len(pending), "untracked global open leaves")
    result.pop("closed_paths")
    result["shards"] = details
    result["frozen_archive"] = FROZEN_SHA
    return result


def git(*args, data=None, env=None, check=True):
    return subprocess.run(["git", *map(str, args)], input=data, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=check, env=env, timeout=100)


def remote_head():
    git("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none", "origin", WORKER_REF)
    return git("rev-parse", "FETCH_HEAD").stdout.decode().strip()


def git_oid(revision, path):
    entry = git("ls-tree", revision, "--", path).stdout
    return entry.split()[2].decode() if entry else None


def load_at(revision, path):
    if revision is None:
        return path.read_bytes() if path.exists() else None
    oid = git_oid(revision, path)
    return git("cat-file", "blob", oid).stdout if oid else None


def publish(path, raw, prior, cell, shard, n):
    """Append only this shard's verified delta to the newest worker head."""
    new_oid = git("hash-object", "-w", "--stdin", data=raw).stdout.decode().strip()
    for retry in range(12):
        try:
            head = remote_head()
            existing = git_oid(head, path)
            if existing == new_oid:
                return new_oid
            require(existing == prior, f"another writer advanced {path}")
            with tempfile.TemporaryDirectory() as temp:
                env = dict(os.environ, GIT_INDEX_FILE=str(Path(temp) / "index"))
                git("read-tree", head, env=env)
                git("update-index", "--add", "--cacheinfo", f"100644,{new_oid},{path}", env=env)
                tree = git("write-tree", env=env).stdout.decode().strip()
                message = f"W113 verify {n} endpoint search nodes for cell {cell}, shard {shard}\n"
                commit = git("commit-tree", tree, "-p", head, data=message.encode()).stdout.decode().strip()
                result = git("push", "--quiet", "origin", f"{commit}:{WORKER_REF}", check=False)
                if result.returncode == 0:
                    return new_oid
        except (subprocess.SubprocessError, OSError) as error:
            print(f"Checkpoint transport retry {retry + 1}: {error}", flush=True)
        time.sleep(min(20, 1 + retry * 2) + .3 * shard)
    raise RuntimeError(f"Could not persist {path}; the full delta is in the artifact")


def context(base, delta, path):
    rows = list(base["base"])
    for i, side in enumerate(path):
        ancestor = path[:i]
        node = delta["nodes"].get(ancestor) or base["nodes"][ancestor]
        require(node["kind"] == "split", "non-split ancestor")
        mask = node["mask"]
        sign = 1 if side == "1" else -1
        rows.append([sign * (2 * ((mask >> k) & 1) - 1) for k in range(13)])
    return rows


def search(args, directory):
    from search_endpoints import Tree, np
    base = read_base(directory, args.cell)
    target = state_file(args.cell, args.shard)
    head = remote_head() if args.publish else None
    local_file = args.output / target.name
    original = load_at(head, target) if args.publish else (local_file.read_bytes() if local_file.exists() else None)
    delta = json.loads(lzma.decompress(original)) if original else blank(base, args.shard)
    prior = git_oid(head, target) if head else None
    # Replay remote bytes before building on them. Other shards remain genuinely open in this view.
    initial = replay(base, {args.shard: delta}, directory)
    print("Initial exact replay:", json.dumps(initial), flush=True)
    atomic(args.output / "replay.json", encode(initial))
    if original:
        atomic(local_file, original)
    queue = collections.deque(delta["pending"])
    verified_count = len(delta["nodes"])
    engine = Tree(args.cell)
    engine.oneleg = True
    engine.squares = True
    session = os.getenv("GITHUB_RUN_ID", "local") + "/" + os.getenv("GITHUB_RUN_ATTEMPT", "1")
    deadline = time.monotonic() + args.seconds
    next_save = time.monotonic() + min(100, args.interval)
    stopping = False

    def stop(*_):
        nonlocal stopping
        stopping = True

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)

    def save(final=False):
        nonlocal verified_count, prior, next_save
        delta["pending"] = list(queue)
        count = len(delta["nodes"])
        if count != verified_count or final:
            result = replay(base, {args.shard: delta}, directory)
            raw = lzma.compress(encode(delta), preset=3)
            atomic(local_file, raw)
            atomic(args.output / "replay.json", encode(result))
            print("Exact checkpoint:", json.dumps(result), flush=True)
            if args.publish and count != verified_count:
                prior = publish(target, raw, prior, args.cell, args.shard, count)
            verified_count = count
        next_save = time.monotonic() + args.interval

    processed = 0
    while queue and not stopping and time.monotonic() < deadline and processed < args.max_steps:
        path = queue[0]
        attempt = delta["retries"].get(path, 0)
        seed = f"{FROZEN_SHA}:{args.cell}:{args.shard}:{path}:{attempt}:{session}"
        engine.rng = np.random.default_rng(int.from_bytes(hashlib.sha256(seed.encode()).digest()[:8], "big"))
        result, mask = engine.attempt(path, np.array(context(base, delta, path), dtype=int))
        queue.popleft()
        if mask is not None:
            delta["nodes"][path] = {"kind": "split", "mask": int(mask)}
            queue.extend((path + "0", path + "1"))
            delta["retries"].pop(path, None)
        elif result.get("kind") in {"empty", "endpoint_mixture"}:
            delta["nodes"][path] = result
            delta["retries"].pop(path, None)
        else:
            delta["retries"][path] = attempt + 1
            queue.append(path)
        processed += 1
        if time.monotonic() >= next_save:
            save()
    save(final=True)


def summary(args, directory):
    head = remote_head() if args.publish else None
    reports = []
    for cell in CELLS:
        base = read_base(directory, cell)
        deltas = {}
        for shard in SHARDS:
            path = state_file(cell, shard)
            raw = load_at(head, path) if head else load_at(None, args.output / path.name)
            if raw:
                deltas[shard] = json.loads(lzma.decompress(raw))
        reports.append(replay(base, deltas, directory))
    report = {"branch_head": head, "cells": reports,
              "all_four_cells_closed": all(row["whole_cell"] for row in reports)}
    atomic(args.output / "global-replay.json", encode(report))
    print(json.dumps(report, indent=2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("search", "summary"))
    parser.add_argument("--cell", type=int, choices=CELLS, default=0)
    parser.add_argument("--shard", type=int, choices=SHARDS, default=0)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=3 * 3600)
    parser.add_argument("--interval", type=int, default=900)
    parser.add_argument("--max-steps", type=int, default=10**9)
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    if args.publish:
        require(os.getenv("GITHUB_REPOSITORY") == "tharunekam/math-work" and
                os.getenv("GITHUB_REF") == WORKER_REF, "wrong publication repository or branch")
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        load_inputs(directory)
        (search if args.mode == "search" else summary)(args, directory)


if __name__ == "__main__":
    main()
