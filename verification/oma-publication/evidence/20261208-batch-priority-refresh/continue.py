"""Continue the archived immutable batch table with strict date windows and independent Git workers."""
from concurrent.futures import ThreadPoolExecutor
from collections import deque
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys
import time


def load_audit(path):
    spec = spec_from_file_location("original_w68_audit", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def created_at(epoch):
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(epoch))


def read_window(audit, lo, hi, budget):
    oma = audit.oma
    query = (f'repo:{oma.UPSTREAM} is:pr is:open base:main in:title "[batch]" '
             f'created:{created_at(lo)}..{created_at(hi)} sort:created-asc')
    schema = oma.BATCH_SEARCH.replace(" changedFiles", "")
    page = oma.publisher_graphql(schema, filter=query)["search"]
    total = page["issueCount"]
    if type(total) is not int or not 0 <= total <= 1000:
        raise ValueError("window exceeds GitHub's exact search limit")
    seen, rows, excluded, cursors = set(), {}, [], set()
    while True:
        budget.check()
        if page["issueCount"] != total or not isinstance(page["nodes"], list):
            raise ValueError("search count changed during pagination")
        for pr in page["nodes"]:
            if not isinstance(pr, dict) or pr.get("repository", {}).get("nameWithOwner", "").lower() != oma.UPSTREAM:
                raise ValueError("unexpected repository or issue in filtered pull request listing")
            number = pr["number"]
            if type(number) is not int or number in seen:
                raise ValueError("duplicate or missing number")
            seen.add(number)
            if pr.get("state") != "OPEN" or pr.get("baseRefName") != "main":
                live = oma.gh_json(f"repos/{oma.UPSTREAM}/pulls/{number}")
                if (live["number"] != number or live["base"]["repo"]["full_name"].lower() != oma.UPSTREAM
                        or (live["state"] == "open" and live["base"]["ref"] == "main")):
                    raise ValueError(f"unconfirmed change in filtered membership for #{number}")
                excluded.append({"pr": number, "state": live["state"], "base": live["base"]["ref"],
                                 "read_at": audit.stamp()})
                continue
            if audit.BATCH_TITLE.match(pr["title"]):
                audit.version(pr)
                rows[number] = pr
        pagination = page["pageInfo"]
        if type(pagination["hasNextPage"]) is not bool:
            raise ValueError("missing pagination flag")
        if not pagination["hasNextPage"]:
            break
        cursor = pagination["endCursor"]
        if not cursor or cursor in cursors or len(seen) >= total:
            raise ValueError("invalid pagination cursor")
        cursors.add(cursor)
        page = oma.publisher_graphql(schema, filter=query, cursor=cursor)["search"]
    if len(seen) != total:
        raise ValueError("window did not return every reported result")
    return rows, excluded


def inventory(audit, budget):
    started = audit.stamp()
    cutoff = int(time.time())
    day = 86400
    first = (cutoff // day - 13) * day
    intervals = [(0, first - 1)]
    for start in range(first, cutoff + 1, day):
        length = 4 * 3600 if cutoff - start < 3 * day else day
        intervals.extend((a, min(cutoff, a + length - 1)) for a in range(start, min(cutoff + 1, start + day), length))
    pending = deque((a, b, 0) for a, b in intervals)
    rows, receipts, paused = {}, [], None
    while pending:
        lo, hi, tries = pending.popleft()
        try:
            budget.check()
            found, excluded = read_window(audit, lo, hi, budget)
            if rows.keys() & found.keys():
                raise ValueError("overlap between disjoint date windows")
            rows.update(found)
            receipts.append({"from": lo, "through": hi, "complete": True, "observed": len(found),
                             "excluded_after_direct_read": excluded})
        except audit.ERRORS + (audit.Paused,) as exc:
            try:
                if isinstance(exc, audit.Paused):
                    raise exc
                budget.failure(exc)
            except audit.Paused as stop:
                paused = str(stop)
                receipts.append({"from": lo, "through": hi, "complete": False, "error": str(stop)})
                break
            if lo != hi and hi - lo > 60 and tries < 5:
                mid = (lo + hi) // 2
                pending.appendleft((mid + 1, hi, tries + 1))
                pending.appendleft((lo, mid, tries + 1))
                continue
            receipts.append({"from": lo, "through": hi, "complete": False, "error": str(exc)[:300]})
    windows = sorted(receipts, key=lambda x: x["from"])
    covered = bool(windows and windows[0]["from"] == 0 and windows[-1]["through"] == cutoff and
                   all(a["through"] + 1 == b["from"] for a, b in zip(windows, windows[1:])))
    return rows, {"started": started, "cutoff_epoch": cutoff, "finished": audit.stamp(), "observed": len(rows),
                  "complete": covered and all(w["complete"] for w in windows), "windows": windows, "pause": paused}


def parallel_git(audit, original, rows, output_cache, budget, location):
    pending = [p for p in rows.values() if output_cache.get(p) is None]
    if len(pending) < 96:
        return original(rows, output_cache, budget, location)
    partitions = [pending[offset::3] for offset in range(3)]
    def solve(item):
        number, group = item
        database = location.parent / f"changed-files-part-{number}.sqlite"
        cache = audit.Cache(database)
        try:
            errors = original({p["number"]: p for p in group}, cache, budget,
                              location.parent / f"commit-graph-part-{number}.git")
            return database, errors, None
        except (audit.InitialFinished, audit.Paused) as exc:
            return database, {}, exc
        finally:
            cache.db.close()
    errors, paused = {}, None
    with ThreadPoolExecutor(max_workers=3) as workers:
        for group, (database, problems, stop) in zip(partitions, workers.map(solve, enumerate(partitions))):
            partial = audit.Cache(database)
            try:
                for pr in group:
                    record = partial.get(pr)
                    if record is None:
                        continue
                    count, paths, _ = record
                    method, merge_base, ahead = partial.db.execute(
                        "SELECT method,merge_base,commits FROM receipts_v1 WHERE pr=? AND base=? AND head=?",
                        audit.version(pr)).fetchone()
                    output_cache.put(dict(pr, changedFiles=count), json.loads(paths), method, merge_base, ahead)
                errors.update(problems)
                if stop is not None:
                    paused = stop
            finally:
                partial.db.close()
    if paused is not None:
        raise paused
    return errors


if __name__ == "__main__":
    audit = load_audit(sys.argv[1])
    original = audit.full_history_stage
    audit.inventory = lambda budget: inventory(audit, budget)
    audit.full_history_stage = lambda rows, cache, budget, location: parallel_git(audit, original, rows, cache, budget, location)
    audit.run(Path(sys.argv[2]), 77)
