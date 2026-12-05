"""Collect actual changed paths on live open [batch] PR versions, including both sides of renames."""
import argparse
from collections import Counter, deque
from contextlib import contextmanager
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sqlite3
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
spec = importlib.util.spec_from_file_location("oma_publish", REPO / "tools/oma_publish.py")
oma = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oma)
PUBLISHER_BASE = "aa0f6ea3d250ce16dc6327e1571a3e53c5029d56"
ERRORS = (oma.Unavailable, ValueError, KeyError, TypeError, AttributeError, IndexError)
BATCH_TITLE = re.compile(r"^\s*\[batch\]", re.I)
SCHEMA = "w68-open-batch-changes-v1"


class Paused(Exception):
    pass


class Budget:
    def __init__(self, minutes):
        self.deadline = time.monotonic() + 60 * minutes
        self.next_quota = 0
        self.quota = {}
        self.paused = None

    def check(self):
        now = time.monotonic()
        if self.paused:
            raise Paused(self.paused)
        if now >= self.deadline:
            raise Paused("time budget reached")
        if now < self.next_quota:
            return
        self.next_quota = now + 45
        rates = oma.gh_json("rate_limit")["resources"]
        self.quota = {key: {f: rates[key][f] for f in ("remaining", "reset")}
                      for key in ("graphql", "core")}
        if any(row["remaining"] <= 35 for row in self.quota.values()):
            self.paused = "reserved rate budget reached"
            raise Paused(self.paused)

    def failure(self, exc):
        if re.search(r"HTTP (403|429)|rate limit|abuse detection", str(exc), re.I):
            self.paused = "GitHub requested backoff"
            raise Paused(self.paused) from (exc if isinstance(exc, Exception) else None)


def stamp():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def packed(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def version(pr):
    base, head = pr["baseRefOid"], pr["headRefOid"]
    if not (oma.GIT_SHA.fullmatch(base or "") and oma.GIT_SHA.fullmatch(head or "")):
        raise ValueError("invalid GitHub PR revision")
    return pr["number"], base, head


@contextmanager
def output_stream(path):
    with path.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as out:
        yield lambda row: out.write((packed(row) + "\n").encode())


def inventory(budget):
    started, rows, receipts = stamp(), {}, []
    upper = int(time.time())
    day = 86400
    start = max(1, (upper // day - 13) * day)
    windows = [(0, start - 1)] + [(lo, min(upper, lo + day - 1)) for lo in range(start, upper + 1, day)]
    paused = None
    for lo, hi in windows:
        observed = {}
        def observe(pr):
            version(pr)
            observed[pr["number"]] = pr
            budget.check()
        info = {"from": lo, "through": hi, "complete": False}
        try:
            budget.check()
            result = oma.open_competing_batches(updated_since="1970-01-01T00:00:00Z", observe=observe,
                                                created_window=(lo, hi))
            if observed != result or rows.keys() & result.keys():
                raise ValueError("observed inventory disagrees with the disjoint listing windows")
            info["complete"] = True
        except ERRORS + (Paused,) as exc:
            info["error"] = str(exc)[:260]
            if isinstance(exc, Paused):
                paused = str(exc)
            else:
                try:
                    budget.failure(exc)
                except Paused as stop:
                    paused = str(stop)
        rows.update(observed)
        info["observed"] = len(observed)
        receipts.append(info)
        if paused:
            break
    info = {"started": started, "cutoff_epoch": upper, "finished": stamp(), "observed": len(rows),
            "complete": len(receipts) == len(windows) and all(r["complete"] for r in receipts),
            "windows": receipts, "pause": paused}
    return rows, info


class Cache:
    def __init__(self, path):
        self.db = sqlite3.connect(path)
        self.db.execute("""CREATE TABLE IF NOT EXISTS files_v1(
            pr INTEGER, base TEXT, head TEXT, changed INTEGER, paths TEXT, checked TEXT,
            PRIMARY KEY(pr,base,head))""")

    def get(self, pr):
        return self.db.execute("SELECT changed,paths,checked FROM files_v1 WHERE pr=? AND base=? AND head=?",
                               version(pr)).fetchone()

    def put(self, pr, paths):
        values = sorted(paths)
        if not all(isinstance(path, str) and path and "\0" not in path for path in values):
            raise ValueError("invalid changed path")
        existing = self.get(pr)
        serialized = packed(values)
        if existing and existing[:2] != (pr["changedFiles"], serialized):
            raise ValueError("incompatible file lists for immutable PR revision")
        with self.db:
            self.db.execute("INSERT OR IGNORE INTO files_v1 VALUES (?,?,?,?,?,?)",
                            (*version(pr), pr["changedFiles"], serialized, stamp()))


def hydrate(rows, cache, budget):
    items = [p for _, p in sorted(rows.items()) if cache.get(p) is None]
    groups = deque(items[i:i + 20] for i in range(0, len(items), 20))
    errors = {}
    group_failures = 0
    while groups:
        budget.check()
        group = groups.popleft()
        try:
            nodes = oma.batch_file_nodes(group)
            group_failures = 0
        except ERRORS as exc:
            budget.failure(exc)
            group_failures += 1
            if group_failures >= 5:
                raise Paused("five consecutive failed grouped API calls; retain coverage and back off") from exc
            time.sleep(min(2 ** group_failures, 16))
            if len(group) > 1:
                middle = len(group) // 2
                groups.extend((group[:middle], group[middle:]))
            else:
                errors[group[0]["number"]] = str(exc)[:260]
            continue
        for i, pr in enumerate(group):
            try:
                row = nodes[f"p{i}"]
                if not row or not BATCH_TITLE.match(row["title"]):
                    raise ValueError("PR is gone or no longer has the [batch] prefix")
                # The lightweight inventory binds head/base/update. The same response
                # supplies both the complete file count and its independently checked list.
                expected = dict(pr, changedFiles=row["changedFiles"])
                paths = oma.complete_batch_file_paths(expected, row)
                cache.put(expected, paths)
            except ERRORS as exc:
                budget.failure(exc)
                errors[pr["number"]] = str(exc)[:260]
        if len(items) > 0 and len(groups) % 20 == 0:
            print(f"remaining request groups: {len(groups)}", flush=True)
    return errors


def watch_function(config):
    exact = set(config["exact_paths"])
    ids = "|".join(re.escape(i) for i in config["target_roots"])
    root_file = re.compile(r"(proofs|statements)/(" + ids + r")\.lean")
    reduction = re.compile(r"reductions/(" + ids + r")\.R[1-9][0-9]*\.lean")
    def watch(path):
        keys = [path] if path in exact else []
        match = root_file.fullmatch(path)
        if match:
            keys.append(match[2])
        else:
            match = reduction.fullmatch(path)
            if match:
                keys.append(match[1])
        return keys
    return watch


def emit(out, cache, inventories, errors, budget, pause):
    config = json.loads((HERE / "watch.json").read_text())
    watch = watch_function(config)
    keys = config["exact_paths"] + config["target_roots"]
    (phase, rows, last) = inventories[-1]
    covered = 0
    counts = Counter()
    hashes = {}
    with output_stream(out / "verified-versions.jsonl.gz") as write:
        for n, base, head, changed, values, checked in cache.db.execute(
                "SELECT pr,base,head,changed,paths,checked FROM files_v1 ORDER BY pr,base,head"):
            write({"pr": n, "base": base, "head": head, "changed_files": changed,
                   "paths": json.loads(values), "checked": checked})
    for label, inv, _ in inventories:
        with output_stream(out / (label + "-watched.jsonl.gz")) as hit:
            for n, pr in sorted(inv.items()):
                rec = cache.get(pr)
                if rec:
                    for path in json.loads(rec[1]):
                        for target in watch(path):
                            hit({"pr": n, "base": pr["baseRefOid"], "head": pr["headRefOid"],
                                 "path": path, "target": target, "updated": pr["updatedAt"]})
        with output_stream(out / (label + "-inventory.jsonl.gz")) as write:
            for n in sorted(inv):
                write(inv[n])
    with output_stream(out / "pr-paths.jsonl.gz") as write, \
         output_stream(out / "watched-paths.jsonl.gz") as hit, \
         output_stream(out / "unresolved.jsonl.gz") as gap:
        for number, pr in sorted(rows.items()):
            n, base, head = version(pr)
            key = {"pr": n, "base": base, "head": head, "updated": pr["updatedAt"]}
            rec = cache.get(pr)
            if rec is None:
                gap({**key, "reason": errors.get(n, "changed paths not verified for this revision")})
                continue
            covered += 1
            changed, paths, when = rec
            values = json.loads(paths)
            write({**key, "author": (pr.get("author") or {}).get("login"), "changed_files": changed,
                   "paths": values, "checked": when})
            for path in values:
                for target in watch(path):
                    hit({**key, "target": target, "path": path})
                    counts[target] += 1
    for path in sorted(out.glob("*.jsonl.gz")):
        with path.open("rb") as f:
            hashes[path.name] = hashlib.file_digest(f, "sha256").hexdigest()
    complete = last["complete"] and covered == len(rows) and phase == "terminal"
    report = {"schema": SCHEMA, "status": "COMPLETE_FOR_LISTED_VERSIONS" if complete else "PARTIAL",
              "repository": oma.UPSTREAM, "base_branch": "main", "prefix": "[batch]",
              "publisher_base": PUBLISHER_BASE, "source": os.environ.get("GITHUB_SHA"),
              "run": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "inventories": {name: info for name, _, info in inventories},
              "reported_inventory": phase, "listed": len(rows), "verified": covered,
              "total_cached_versions": cache.db.execute("SELECT COUNT(*) FROM files_v1").fetchone()[0],
              "unresolved": len(rows) - covered, "pause": pause, "last_quota": getattr(budget,"quota",{}),
              "watched_path_observations": {k: counts[k] for k in keys}, "checksums": hashes,
              "claim_clearance": False, "finished": stamp(),
              "interpretation": "Paths touched by the observed PR version include both names of a rename. A match alone does not establish an addition, acceptance or canonical landing. Refresh membership and versions again before publishing or claiming; partial output cannot establish absence."}
    (out / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True), flush=True)


def run(out, minutes):
    out.mkdir(parents=True, exist_ok=True)
    cache = Cache(out / "cache.sqlite")
    budget = Budget(minutes)
    inventories, errors, pause = [], {}, None
    try:
        for label in ("initial", "terminal"):
            rows, info = inventory(budget)
            inventories.append((label, rows, info))
            print(f"{label} inventory: {info}", flush=True)
            if info["pause"]:
                raise Paused(info["pause"])
            errors.update(hydrate(rows, cache, budget))
    except (Paused,) + ERRORS as exc:
        pause = str(exc)[:260]
    finally:
        if inventories:
            emit(out, cache, inventories, errors, budget, pause)
        cache.db.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("open-batch-result"))
    parser.add_argument("--minutes", type=int, choices=range(1, 81), default=65)
    args = parser.parse_args()
    run(args.out, args.minutes)
