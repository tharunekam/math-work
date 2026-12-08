"""Read the complete authored PR roster and compare incoming Lean blobs with one exact upstream tree."""
import datetime
import json
import os
import pathlib
import subprocess
import urllib.error
import urllib.parse
import urllib.request

REPO = "lefttosolve2/open-math-agents"
API = "https://api.github.com"
OUT = pathlib.Path("result")
OUT.mkdir(exist_ok=True)
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
rows = []
problems = []
exhausted = False

def read(route):
    global exhausted
    if exhausted:
        return None
    req = urllib.request.Request(API + route, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "User-Agent": "math-work-authored-release-audit",
    })
    try:
        with urllib.request.urlopen(req, timeout=45) as response:
            return json.load(response)
    except urllib.error.HTTPError as exc:
        problems.append({"route": route, "http": exc.code, "response": exc.read(700).decode(errors="replace")})
        if exc.code == 429 or (exc.code == 403 and exc.headers.get("X-RateLimit-Remaining") == "0"):
            exhausted = True
    except (OSError, ValueError) as exc:
        problems.append({"route": route, "error": str(exc)[:300]})
    return None

def run(*args):
    return subprocess.run(args, text=True, encoding="utf-8", capture_output=True, check=True)

query = urllib.parse.urlencode({"q": "repo:" + REPO + " is:open is:pr author:tharunekam", "per_page": 100})
started = now()
roster = read("/search/issues?" + query)
base = read("/repos/" + REPO + "/git/ref/heads/main")
if not roster or not base:
    (OUT / "authored-audit.json").write_text(json.dumps({"started": started, "errors": problems}, indent=2) + "\n")
    raise SystemExit("GitHub did not supply the roster and base")
sha = base["object"]["sha"]
items = list(roster["items"])
incomplete = bool(roster.get("incomplete_results"))
page = 2
while len(items) < min(roster["total_count"], 1000):
    more = read("/search/issues?" + query + "&page=" + str(page))
    if not more or not more.get("items"):
        incomplete = True
        break
    incomplete |= bool(more.get("incomplete_results"))
    items.extend(more["items"])
    page += 1
complete_roster = not incomplete and len({x["number"] for x in items}) == roster["total_count"]
tree_ready = False
try:
    run("git", "init", "--quiet", "upstream")
    run("git", "-C", "upstream", "fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
        "https://github.com/" + REPO + ".git", sha)
    tree_ready = run("git", "-C", "upstream", "rev-parse", "FETCH_HEAD").stdout.strip() == sha
except (OSError, subprocess.CalledProcessError) as exc:
    problems.append({"git_tree_error": str(exc)[:300]})
for item in items:
    number = item["number"]
    row = {"number": number, "title": item["title"], "url": item["html_url"]}
    rows.append(row)
    if not item["title"].lower().startswith("[batch]"):
        row["kind"] = "proposal"
        continue
    row["kind"] = "batch"
    path = "/repos/" + REPO + "/pulls/" + str(number)
    pr = read(path)
    if not pr:
        continue
    row.update(head=pr["head"]["sha"], base=pr["base"]["ref"], author=pr["user"]["login"],
               state=pr["state"], merged=pr["merged"], mergeable=pr["mergeable_state"],
               changedFiles=pr["changed_files"], comments=pr["comments"], reviewComments=pr["review_comments"])
    files = []
    for page in range(1, 1 + (pr["changed_files"] + 99) // 100):
        data = read(path + "/files?per_page=100&page=" + str(page))
        if data is None:
            break
        files.extend({"path": f["filename"], "incoming": f["sha"], "change": f["status"]} for f in data)
    row["filesComplete"] = len(files) == row["changedFiles"]
    row["files"] = files
    canonical = {}
    if tree_ready and files:
        listing = run("git", "-C", "upstream", "ls-tree", "-z", sha, "--", *[f["path"] for f in files]).stdout
        for entry in listing.split("\0"):
            if entry:
                metadata, relative = entry.split("\t", 1)
                canonical[relative] = metadata.split()[2]
    for f in files:
        if tree_ready:
            f["canonical"] = canonical.get(f["path"])
            f["canonicalState"] = "absent" if f["canonical"] is None else (
                "same" if f["canonical"] == f["incoming"] else "different")
    reviews = read(path + "/reviews?per_page=100")
    if isinstance(reviews, list):
        row["reviews"] = [{"state": r["state"], "author": r["user"]["login"], "submitted": r["submitted_at"]} for r in reviews]
    checks = read("/repos/" + REPO + "/commits/" + row["head"] + "/check-runs?per_page=100")
    if checks:
        row["checks"] = [{"name": c["name"], "status": c["status"], "conclusion": c["conclusion"]} for c in checks["check_runs"]]
    verified = read(path)
    row["headStable"] = bool(verified and verified["head"]["sha"] == row["head"])
    row["filesComplete"] = row["filesComplete"] and row["headStable"]
    if exhausted:
        break
report = {"started": started, "finished": now(), "canonical": sha, "treeReady": tree_ready,
          "reportedOpenPRs": roster["total_count"], "completeRoster": complete_roster,
          "completeBatches": sum(r.get("filesComplete", False) for r in rows), "rows": rows, "errors": problems}
(OUT / "authored-audit.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
print("AUTHORED_AUDIT", json.dumps({k: report[k] for k in ("canonical","treeReady","reportedOpenPRs","completeRoster","completeBatches")}))
for row in rows:
    if row.get("kind") == "batch":
        print("AUTHORED_BATCH", row["number"], row.get("state"), row.get("filesComplete"),
              [(f["path"],f.get("canonicalState")) for f in row.get("files",[])])
