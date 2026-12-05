"""Reconcile W116 with the current PR versions and the signed/pending site indexes."""
import argparse
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sqlite3
import urllib.parse
import urllib.request
import zipfile

ROOT = Path.cwd()
OUT = ROOT / "w116-result"
OUT.mkdir(exist_ok=True)
PACKET = json.loads((ROOT / "release/research/math-fleet/workers/w116/delivery/READY_FOR_PUBLISH.json").read_text())
WATCH = set(PACKET["exclusion_paths"])
assert len(WATCH) == 13 and PACKET["fork_head"] == "37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8"
SEED_SHA = "f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28"
SEED_RUN = 47542558178


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def save(name, obj):
    (OUT / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def site():
    report = {"observed_at": now(), "queries": {}}
    for route, extra in [("queue", {}), ("pending", {"by": "tharunekam"})]:
        query = urllib.parse.urlencode({"view": "earliest", "paths": ",".join(sorted(WATCH)), **extra})
        request = urllib.request.Request("https://lefttosolve.com/api/" + route + "?" + query,
                                         headers={"User-Agent": "OMA-W116-publication-check"})
        with urllib.request.urlopen(request, timeout=35) as response:
            if response.status != 200:
                raise ValueError("site lookup failed")
            value = json.load(response)
        if route == "queue" and value.get("live") is not True:
            raise ValueError("live signed lookup was not available")
        if not isinstance(value.get("earliest"), dict):
            raise ValueError("site lookup omitted the exact-path map")
        report["queries"][route] = value
    report["clear"] = not any(v["earliest"] for v in report["queries"].values())
    print("LIVE_SITE", json.dumps(report), flush=True)
    return report


def census():
    path = ROOT / "w68/research/math-fleet/workers/w68/open-batch-index/audit.py"
    spec = importlib.util.spec_from_file_location("w68_inventory", path)
    w68 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(w68)
    archive = ROOT / "w245.zip"
    if hashlib.sha256(archive.read_bytes()).hexdigest() != SEED_SHA:
        raise ValueError("prior complete census ZIP digest differs")
    with zipfile.ZipFile(archive) as z:
        db_member = next(x for x in z.namelist() if Path(x).name == "cache.sqlite")
        (OUT / "cache.sqlite").write_bytes(z.read(db_member))
    cache = w68.Cache(OUT / "cache.sqlite")
    # Keep only genuinely native empty diffs. Earlier GitHub file connections
    # sometimes reported an empty page for a PR whose Git trees differed.
    with cache.db:
        cache.db.execute("""DELETE FROM files_v1 AS f WHERE f.changed=0 AND NOT EXISTS
            (SELECT 1 FROM receipts_v1 AS r WHERE r.pr=f.pr AND r.base=f.base AND r.head=f.head
             AND r.method='git-complete-dag' AND length(r.merge_base)=40)""")
        cache.db.execute("""DELETE FROM receipts_v1 AS r WHERE NOT EXISTS
            (SELECT 1 FROM files_v1 AS f WHERE f.pr=r.pr AND f.base=r.base AND f.head=r.head)""")
    report = {"started": now(), "seed_artifact": 15947588488, "seed_run": SEED_RUN,
              "seed_sha256": SEED_SHA, "complete": False}
    budget = w68.Budget(90)
    try:
        rows, roster = w68.inventory(budget)
        if not roster["complete"]:
            raise ValueError("initial all-author membership had gaps")
        report["roster"] = roster
        repo = OUT / "native.git"
        for pass_number in range(2):
            missing = {n:p for n,p in rows.items() if cache.get(p) is None}
            print("ROSTER", pass_number, len(rows), "new versions", len(missing), flush=True)
            # Nonempty terminal API connections are a fast independent route.
            # The stock native comparator handles every missing or empty version.
            if missing:
                try:
                    w68.hydrate(missing, cache, budget)
                except (w68.Paused, w68.ApiFailure) as error:
                    print("API path read:", str(error)[:250], flush=True)
                with cache.db:
                    for pr in missing.values():
                        version = w68.version(pr)
                        row = cache.get(pr)
                        if row is not None and row[0] == 0:
                            cache.db.execute("DELETE FROM files_v1 WHERE pr=? AND base=? AND head=?", version)
                            cache.db.execute("DELETE FROM receipts_v1 WHERE pr=? AND base=? AND head=?", version)
                w68.full_history_stage(missing, cache, budget, repo)
            unresolved = [n for n,p in rows.items() if cache.get(p) is None]
            report["unresolved"] = unresolved
            if unresolved:
                raise ValueError(f"{len(unresolved)} current immutable versions remain unresolved")
            if pass_number == 0:
                cutoff = dt.datetime.fromtimestamp(roster["cutoff_epoch"], dt.timezone.utc) - dt.timedelta(minutes=2)
                delta = w68.oma.open_competing_batches(updated_since=cutoff.strftime("%Y-%m-%dT%H:%M:%SZ"))
                rows.update(delta)
                report["refresh_rows"] = len(delta)
        hits = []
        with gzip.open(OUT / "current-paths.jsonl.gz", "wt") as f:
            for n,p in sorted(rows.items()):
                count, raw_paths, _ = cache.get(p)
                paths = json.loads(raw_paths)
                for item in sorted(WATCH.intersection(paths)):
                    hits.append({"pr":n,"path":item,"head":p["headRefOid"],"base":p["baseRefOid"]})
                print(json.dumps({"pr":n,"head":p["headRefOid"],"base":p["baseRefOid"],
                                  "changed":count,"paths":paths}, separators=(",",":")), file=f)
        report.update(complete=True, verified_versions=len(rows), hits=hits, terminal_site=site())
        report["eligible_at_observation"] = not hits and report["terminal_site"]["clear"]
        print("EXACT_TERMINAL", json.dumps({k:v for k,v in report.items() if k != "roster"}), flush=True)
    finally:
        report["finished"] = now()
        save("terminal.json", report)
        cache.db.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-only", action="store_true")
    args = parser.parse_args()
    if args.site_only:
        save("initial-site.json", site())
    else:
        census()
