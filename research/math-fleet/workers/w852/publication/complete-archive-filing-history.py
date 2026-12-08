"""Trace accepted fleet sources through the public receipt journal and contributor PR history."""
import concurrent.futures
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

root = Path(__file__).resolve().parent
output = Path("receipt")
output.mkdir(exist_ok=True)
manifest = json.loads(Path(sys.argv[1]).read_bytes())
paths = {row["path"]: row for row in manifest["files"]}
focus = {
    "proofs/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H1.lean",
    "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.lean",
    "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H4.lean",
    "proofs/oeis-a075788.R1.H3.R1.H2.lean",
}
for p in focus: paths.setdefault(p, {"path":p})
assert len(paths) == 144
github = "https://api.github.com"
site = "https://lefttosolve.com"

def get(url):
    headers = {"User-Agent": "math-work-vega13-reconciliation"}
    if url.startswith(github + "/") and os.getenv("GH_TOKEN"):
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
    for attempt in range(5):
        try:
            request = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(request, timeout=40) as response:
                return json.load(response)
        except (urllib.error.URLError, TimeoutError):
            if attempt == 4:
                raise
            time.sleep(2 ** attempt)

def ledger():
    prior = 0
    tail = prior
    matches = []
    pages = 0
    recent = get(site + "/api/receipts?after=" + str(prior) + "&limit=1000")
    while True:
        page = recent["receipts"]
        if not page:
            break
        assert page[0]["seq"] == tail + 1
        assert all(b["seq"] == a["seq"] + 1 for a,b in zip(page,page[1:]))
        matches.extend(r for r in page if r["path"] in paths)
        tail = page[-1]["seq"]
        pages += 1
        if pages % 25 == 0:
            (output / "journal-partial.json").write_text(json.dumps({"first":1, "through":tail,"matches":matches}) + "\n")
            print("LEDGER_PROGRESS", pages, tail, len(matches), flush=True)
        recent = get(site + "/api/receipts?after=" + str(tail) + "&limit=1000")
    return {"after":prior, "through":tail, "pages":pages, "matches":matches}

def github_prs():
    owner = "tharunekam"
    query = urllib.parse.urlencode({"q":"repo:lefttosolve2/open-math-agents is:pr author:" + owner,"per_page":100})
    url = github + "/search/issues?" + query
    page = 1
    hits = []
    while True:
        data = get(url + "&page=" + str(page))
        assert not data.get("incomplete_results") and data["total_count"] < 1000
        hits.extend(data["items"])
        if len(hits) >= data["total_count"]: break
        assert data["items"]
        page += 1
    def check(pr):
        u = github + "/repos/lefttosolve2/open-math-agents/pulls/" + str(pr["number"]) + "/files?per_page=100"
        page = 1
        seen = []
        while True:
            files = get(u + "&page=" + str(page))
            seen.extend({"path":f["filename"],"blob":f["sha"]} for f in files if f["filename"] in paths)
            if len(files) < 100: break
            page += 1
        return {"number":pr["number"],"state":pr["state"],"url":pr["html_url"],"files":seen}
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        checked = list(pool.map(check, hits))
    return {"all_author_prs_checked":len(checked), "matches":[r for r in checked if r["files"]]}

def live():
    result = {tag:{} for tag in ("signed","all_open","other_open")}
    groups = [sorted(paths)[i:i+16] for i in range(0,len(paths),16)]
    for tag, endpoint, author in [("signed","queue",None),("all_open","pending","lefttosolve2"),("other_open","pending","tharunekam")]:
        for index, group in enumerate(groups):
            params = {"view":"earliest","paths":",".join(group)}
            if author: params["by"] = author
            record = get(site + "/api/" + endpoint + "?" + urllib.parse.urlencode(params))
            assert isinstance(record.get("earliest"), dict)
            if tag == "signed": assert record.get("live") is True
            for key,entry in record["earliest"].items():
                matched = [p for p in group if p == key or Path(p).stem.lower() == key.lower()]
                assert matched, (key,group)
                for p in matched: result[tag][p] = entry
            (output / (tag+"-"+str(index)+".json")).write_text(json.dumps(record)+"\n")
    return result

jobs = {"ledger":ledger,"author_pull_requests":github_prs,"live_index":live}
failed = []
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    futures = {pool.submit(f):name for name,f in jobs.items()}
    for future in concurrent.futures.as_completed(futures):
        name = futures[future]
        try:
            record = future.result()
            (output / (name + ".json")).write_text(json.dumps(record, indent=2) + "\n")
            if name == "live_index":
                display = {k:{p:v[p] for p in focus if p in v} for k,v in record.items()}
            elif name == "ledger":
                display = {"through":record["through"],"pages":record["pages"],"archived_path_hits":len(record["matches"]),
                           "focus":[r for r in record["matches"] if r["path"] in focus]}
            else:
                display = {"checked":record["all_author_prs_checked"],"archive_pr_hits":len(record["matches"]),
                           "focus":[pr for pr in record["matches"] if any(r["path"] in focus for r in pr["files"])]}
            print("ARCHIVE_FILING_ORDER",name,json.dumps(display),flush=True)
        except Exception as exc:
            failed.append(name)
            print("ARCHIVE_FILING_ORDER_ERROR",name,type(exc).__name__,str(exc),flush=True)
if failed: sys.exit(1)
