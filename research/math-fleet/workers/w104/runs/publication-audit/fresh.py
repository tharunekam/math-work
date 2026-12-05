"""Read canonical Git, both public priority indexes, and known upstream PRs."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import json
import os
import re
import subprocess
import sys
import tempfile
import time


def fetch(url, github=False):
    headers = {"User-Agent": "w104-exact-proof-publication-audit"}
    if github:
        headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
    for retry in range(3):
        try:
            with urlopen(Request(url, headers=headers), timeout=25) as response:
                return json.load(response)
        except OSError:
            if retry == 2:
                raise
            time.sleep(2 ** retry)


def priority(query):
    service, paths = query
    params = {"view": "earliest", "paths": ",".join(paths)}
    if service == "pending":
        params["by"] = "tharunekam"
    data = fetch("https://lefttosolve.com/api/" + service + "?" + urlencode(params))
    if not isinstance(data.get("earliest"), dict):
        raise ValueError("missing earliest map in " + service)
    if service == "queue" and data.get("live") is not True:
        raise ValueError("queue is not live")
    return service, paths, data["earliest"]


def evidence_for_pr(number):
    api = "https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/" + str(number)
    pr = fetch(api, github=True)
    files = []
    for page in range(1, 32):
        batch = fetch(api + "/files?" + urlencode({"page": page, "per_page": 100}), github=True)
        files.extend(item["filename"] for item in batch)
        if len(batch) < 100:
            break
    if len(files) != pr["changed_files"]:
        raise ValueError("incomplete changed paths for PR " + str(number))
    return number, {"state": pr["state"], "merged": pr["merged"], "base": pr["base"]["ref"],
                    "author": pr["user"]["login"], "head": pr["head"]["sha"], "files": files}


def checked_pr(number):
    try:
        return evidence_for_pr(number)
    except (OSError, ValueError) as exc:
        # The public PR-files endpoint can return 500 for very large batches.
        # Its failure does not invalidate canonical Git or either site's exact-path result.
        return number, {"state": "unverified", "files": [], "error": str(exc)}


def immediate(path):
    kind, name = path.split("/", 1)
    stem = name.removesuffix(".lean")
    if kind == "statements":
        return None
    if kind == "reductions":
        stem = re.sub(r"\.R[0-9]+$", "", stem)
    if re.search(r"\.R[0-9]+\.H[0-9]+$", stem):
        return "reductions/" + stem.rsplit(".", 1)[0] + ".lean"
    return "statements/" + stem + ".lean"


def main(output):
    cfg = json.loads(Path(__file__).with_name("scope.json").read_bytes())
    records = cfg["records"]
    exact = {r["path"] for r in records}
    checks = sorted(exact | {p for path in exact if (p := immediate(path))})
    with tempfile.TemporaryDirectory() as temp:
        subprocess.run(["git", "clone", "--bare", "--quiet", "--filter=blob:none", "--depth=1",
                        "--single-branch", "--branch", "main",
                        "https://github.com/lefttosolve2/open-math-agents.git", temp], check=True)
        def git(*args):
            return subprocess.check_output(["git", "-C", temp, *args], text=True)
        head = git("rev-parse", "HEAD").strip()
        tree = {line.split("\t")[1]: line.split()[2] for line in
                git("ls-tree", "HEAD", "--", *checks).splitlines()}
    batches = [(s, checks[i:i+12]) for s in ("pending", "queue") for i in range(0,len(checks),12)]
    priority_by_path = {p: {} for p in checks}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for service, group, hits in pool.map(priority, batches):
            for target in group:
                hit = hits.get(target) or hits.get(Path(target).stem) or hits.get(Path(target).stem.lower())
                if hit:
                    priority_by_path[target][service] = hit
        numbers = set(cfg["known_prs"].values()) | set(cfg.get("extra_prs", []))
        prior = dict(pool.map(checked_pr, sorted(numbers)))
    for row in records:
        p = row["path"]
        row["canonical_blob"] = tree.get(p)
        row["priority"] = priority_by_path[p]
        row["known_open_prs"] = [n for n, pr in prior.items() if pr["state"] == "open"
                                 and pr["base"] == "main" and p in pr["files"]]
        parent = immediate(p)
        if parent:
            row["prerequisite"] = {"path":parent,"canonical_blob":tree.get(parent),
                                   "priority":priority_by_path[parent]}
    out = {"checked_at":datetime.now(timezone.utc).isoformat(),"upstream_main":head,
           "paths_checked":len(checks),"checks":["Git tree","signed priority","pending priority",
              "known open PR changed files"],"records":records,
           "pr_path_rechecks_complete": all("error" not in value for value in prior.values()),
           "pulls":{n:{k:v for k,v in pr.items() if k!="files"} for n,pr in prior.items()}}
    Path(output).write_text(json.dumps(out, indent=2)+"\n")
    errors = {n: pr["error"] for n, pr in prior.items() if "error" in pr}
    if errors:
        print("Ancillary PR path reads requiring independent evidence:", errors)
    print("checked", len(records), "destinations and", len(checks), "distinct destination/prerequisite paths")
    for row in records:
        if not row["canonical_blob"] and not row["priority"] and not row["known_open_prs"]:
            print("requires separate owner and prerequisite review:", row["path"])


if __name__ == "__main__":
    main(sys.argv[1])
