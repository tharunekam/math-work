"""Project durable batch inventories onto W406 and complete its small missing head set."""
import concurrent.futures
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

SOURCE = Path(__file__).with_name("batch-projection-input.json")
INPUT = json.loads(SOURCE.read_text())
ROOT = INPUT["root_id"]
FAMILIES = INPUT["family_roots"]
TARGETS = set(INPUT["exact_paths"])
REPOSITORY = "lefttosolve2/open-math-agents"
TOKEN = os.environ["GH_TOKEN"]
OUTPUT = Path(sys.argv[1])
OUTPUT.parent.mkdir(parents=True, exist_ok=True)


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def relevant(paths):
    matches = []
    for path in paths:
        name = path.split("/", 1)
        if len(name) != 2 or name[0] not in ("proofs", "reductions", "statements"):
            continue
        stem = name[1].removesuffix(".lean")
        if any(stem == family or stem.startswith(family + ".") for family in FAMILIES):
            matches.append(path)
    return sorted(set(matches))


def request(route, payload=None):
    url = "https://api.github.com/" + route
    data = None if payload is None else json.dumps(payload).encode()
    headers = {
        "Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "User-Agent": "math-fleet-w406-immutable-path-projector",
    }
    for attempt in range(3):
        try:
            req = urllib.request.Request(url, data=data, headers=headers)
            with urllib.request.urlopen(req, timeout=40) as response:
                content = response.read()
                return json.loads(content) if content else {}
        except (urllib.error.URLError, TimeoutError):
            if attempt == 2:
                raise
            time.sleep(attempt + 1)


def metadata(numbers):
    fields = "number state headRefOid baseRefOid changedFiles"
    items = " ".join(f"p{number}:pullRequest(number:{number}){{{fields}}}"
                     for number in numbers)
    query = 'query { repository(owner:"lefttosolve2",name:"open-math-agents"){ ' + items + " } }"
    try:
        result = request("graphql", {"query": query})
        rows = (result.get("data") or {}).get("repository") or {}
        good = {number: rows.get("p" + str(number)) for number in numbers}
        missing = [number for number, row in good.items() if row is None]
        good = {number: row for number, row in good.items() if row is not None}
    except (urllib.error.URLError, TimeoutError):
        good, missing = {}, numbers
    if len(missing) == len(numbers) and len(numbers) > 1:
        middle = len(numbers) // 2
        good.update(metadata(numbers[:middle]))
        good.update(metadata(numbers[middle:]))
        return good
    for number in missing:
        row = request(f"repos/{REPOSITORY}/pulls/{number}")
        good[number] = {
            "number": number,
            "state": row["state"].upper(),
            "headRefOid": row["head"]["sha"],
            "baseRefOid": row["base"]["sha"],
            "changedFiles": row["changed_files"],
        }
    return good


def fresh_paths(initial):
    number = initial["number"]
    before = initial
    for attempt in range(3):
        records = []
        for page in range(1, 31):
            values = request(f"repos/{REPOSITORY}/pulls/{number}/files?per_page=100&page={page}")
            if not isinstance(values, list):
                raise ValueError(f"PR {number} changed-file response is not a list")
            records.extend(values)
            if len(values) < 100:
                break
        after = metadata([number])[number]
        if after["state"] != "OPEN":
            return {"pr": number, "closed": True, "metadata": after}
        if (before["headRefOid"] == after["headRefOid"]
                and before["baseRefOid"] == after["baseRefOid"]
                and before["changedFiles"] == after["changedFiles"]
                and len(records) == after["changedFiles"]):
            paths = sorted({path for row in records
                            for path in (row["filename"], row.get("previous_filename"))
                            if path})
            return {"pr": number, "head": after["headRefOid"], "base": after["baseRefOid"],
                    "changed_files": after["changedFiles"], "records": records,
                    "paths": paths, "observed": now(), "before": before, "after": after}
        before = after
    raise ValueError(f"PR {number} has a moving or truncated file inventory")


def work():
    result = {
        "schema": "math-fleet.w406-batch-projection.v1",
        "started": now(),
        "worker_commit": os.environ["GITHUB_SHA"],
        "workflow_run": int(os.environ["GITHUB_RUN_ID"]),
        "workflow_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "input_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "root_id": ROOT,
        "family_roots": FAMILIES,
        "exact_paths": sorted(TARGETS),
        "publication_scope": INPUT["publication_scope"],
        "baseline": {},
        "delta": {},
        "supplement": {"requested": INPUT["supplemental_prs"], "resolved": [], "errors": []},
        "hits": [],
        "complete": False,
    }
    result["predecessors"] = []
    for predecessor in INPUT.get("predecessors", [INPUT["predecessor"]]):
        route = f"repos/tharunekam/math-work/actions/runs/{predecessor['run']}"
        previous = request(route)
        assert previous["head_sha"] == predecessor["head"]
        assert previous["head_branch"] == predecessor["branch"]
        observed = dict(predecessor, observed_status=previous["status"])
        result["predecessors"].append(observed)
        if previous["status"] == "queued":
            try:
                request(route + "/cancel", {})
                observed["cancellation"] = "requested"
            except Exception as error:
                after = request(route)
                observed["after_request"] = after["status"]
                observed["request_error"] = type(error).__name__ + " " + str(error)
                if predecessor.get("same_scope", True) and after["status"] not in ("completed", "queued"):
                    result.update(disposition="PREDECESSOR_ACTIVE", finished=now())
                    OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
                    return
        elif previous["status"] != "completed" and predecessor.get("same_scope", True):
            result.update(disposition="PREDECESSOR_ACTIVE", finished=now())
            OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
            return
    seed = {}
    baseline = INPUT["baseline"]
    empty = {(row["pr"], row["head"]): row
             for row in baseline["empty_three_dot_tree_certificates"]}
    for row in empty.values():
        assert row["head_tree"] == row["merge_base_tree"]
        assert row["disposition"] == "verified_empty"
    for certificate in INPUT["head_tree_certificates"]:
        root, proofs = certificate["root_tree"], certificate["proofs_tree"]
        assert certificate["head"] == certificate["commit"]["sha"]
        assert not root["truncated"] and not proofs["truncated"]
        assert len(root["tree"]) == 1 and root["tree"][0]["path"] == "proofs"
        assert root["tree"][0]["sha"] == proofs["sha"]
        assert certificate["commit"]["tree"]["sha"] == root["sha"]
        paths = ["proofs/" + row["path"] for row in proofs["tree"]]
        assert all(row["type"] == "blob" for row in proofs["tree"])
        assert paths == certificate["paths"]
        assert not relevant(paths)

    with tempfile.TemporaryDirectory() as temporary:
        archive_path = Path(temporary) / "baseline.zip"
        with archive_path.open("wb") as output:
            subprocess.run(
                ["gh", "api", f"repos/tharunekam/math-work/actions/artifacts/{baseline['artifact']}/zip"],
                stdout=output, check=True, timeout=180)
        digest = hashlib.sha256(archive_path.read_bytes()).hexdigest()
        assert digest == baseline["archive_sha256"]
        path_count = 0
        empty_observed = []
        with zipfile.ZipFile(archive_path) as archive:
            clearance = json.loads(archive.read("clearance.json"))
            assert clearance["terminal_profiles"]["gaps"] == 0
            with archive.open("current-changed-paths.jsonl.gz") as raw:
                with gzip.GzipFile(fileobj=raw) as compressed:
                    for line in compressed:
                        row = json.loads(line)
                        key = (row["pr"], row["head"])
                        assert key not in seed
                        assert len(row["paths"]) == len(set(row["paths"]))
                        if not row["paths"]:
                            assert key in empty
                            empty_observed.append(empty[key])
                        path_count += len(row["paths"])
                        seed[key] = relevant(row["paths"])
                        result["hits"].extend({"source": "baseline", "pr": key[0],
                                               "head": key[1], "path": path}
                                              for path in seed[key])
        assert len(seed) == baseline["versions"] == 6464
        assert path_count == baseline["paths"] == 264728
        result["baseline"] = {
            "artifact": baseline["artifact"], "sha256": digest,
            "versions": len(seed), "path_count": path_count,
            "empty_tree_certificates": empty_observed,
            "clearance": clearance,
            "projected_head_versions": sorted([number, head] for number, head in seed),
        }

    OUTPUT.write_text(json.dumps(result, indent=2) + "\n")

    for row in INPUT["delta_rows"]:
        key = (row["pr"], row["head"])
        matches = relevant(row["paths"])
        seed[key] = matches
        result["hits"].extend({"source": "archived_delta", "pr": key[0],
                               "head": key[1], "path": path} for path in matches)
    result["delta"] = {
        "aggregate": INPUT["delta_aggregate"],
        "observed": INPUT["historical_delta_observed"],
        "versions": len(INPUT["delta_rows"]),
        "paths": sum(len(row["paths"]) for row in INPUT["delta_rows"]),
        "head_tree_absence": INPUT["head_tree_certificates"],
        "recovered_errors": INPUT["recovered_errors"],
    }
    OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
    numbers = INPUT["supplemental_prs"]
    assert len(numbers) == len(set(numbers)) == 132
    groups = [numbers[index:index + 25] for index in range(0, len(numbers), 25)]
    snapshots = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for values in pool.map(metadata, groups):
            snapshots.update(values)
    assert set(snapshots) == set(numbers)
    todo = []
    for number in numbers:
        row = snapshots[number]
        key = (number, row["headRefOid"])
        if row["state"] != "OPEN":
            result["supplement"]["resolved"].append({"pr": number, "closed": True, "metadata": row})
        elif key in seed:
            result["supplement"]["resolved"].append({
                "pr": number, "head": key[1], "reused": True, "metadata": row,
                "hits": seed[key]})
        else:
            todo.append(row)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futures = {pool.submit(fresh_paths, row): row for row in todo}
        for future in concurrent.futures.as_completed(futures):
            original = futures[future]
            try:
                row = future.result()
                result["supplement"]["resolved"].append(row)
                result["hits"].extend({"source": "supplement", "pr": row["pr"],
                                       "head": row["head"], "path": path}
                                      for path in relevant(row.get("paths", [])))
            except Exception as error:
                result["supplement"]["errors"].append({
                    "pr": original["number"], "head": original["headRefOid"],
                    "error": type(error).__name__ + " " + str(error)})
    result["supplement"]["fresh_required"] = len(todo)
    result["supplement"]["finished"] = now()
    result["complete"] = (len(result["supplement"]["resolved"]) == len(numbers)
                          and not result["supplement"]["errors"])
    result["finished"] = now()
    OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "baseline_versions": result["baseline"]["versions"],
        "delta_versions": result["delta"]["versions"],
        "supplement_resolved": len(result["supplement"]["resolved"]),
        "supplement_fresh": len(todo), "errors": result["supplement"]["errors"],
        "hits": result["hits"], "complete": result["complete"]}), flush=True)


if __name__ == "__main__":
    try:
        work()
    except Exception as error:
        failure = json.loads(OUTPUT.read_text()) if OUTPUT.exists() else {
            "schema": "math-fleet.w406-batch-projection.v1",
            "worker_commit": os.environ["GITHUB_SHA"],
            "workflow_run": int(os.environ["GITHUB_RUN_ID"]),
            "root_id": ROOT,
            "exact_paths": sorted(TARGETS),
        }
        failure.update(complete=False, finished=now(),
                       fatal_error=type(error).__name__ + " " + str(error))
        OUTPUT.write_text(json.dumps(failure, indent=2) + "\n")
        print(json.dumps({"complete": False, "fatal_error": failure["fatal_error"]}), flush=True)
