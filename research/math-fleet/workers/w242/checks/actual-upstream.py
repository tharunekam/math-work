"""Record canonical proof objects and the public receipts governing two active proofs."""
from datetime import datetime, timezone
import html.parser
import json
import os
from pathlib import Path
import re
import subprocess
from urllib import error, parse, request

BASE = "https://lefttosolve.com"
PATHS = [
    "proofs/wp-shephard-s-problem-a-k-a-durer-s-conjecture.R1.H1.lean",
    "proofs/mo-270482.lean",
]


class Visible(html.parser.HTMLParser):
    def __init__(self):
        super().__init__()
        self.hidden = 0
        self.parts = []

    def handle_starttag(self, tag, attrs):
        if tag in {"script", "style"}:
            self.hidden += 1

    def handle_endtag(self, tag):
        if tag in {"script", "style"}:
            self.hidden = max(0, self.hidden - 1)

    def handle_data(self, data):
        if not self.hidden and data.strip():
            self.parts.append(" ".join(data.split()))


def public_page(path, as_json=False):
    url = BASE + path
    try:
        with request.urlopen(request.Request(url, headers={"User-Agent": "OMA-publication-check/1.0"}), timeout=30) as response:
            body = response.read(3_000_000).decode("utf-8", "replace")
            final_url = response.geturl()
            status = response.status
    except error.HTTPError as exc:
        return {"url": url, "http": exc.code}
    except (OSError, TimeoutError) as exc:
        return {"url": url, "error": str(exc)}
    if as_json:
        try:
            data = json.loads(body)
        except ValueError:
            return {"url": url, "http": status, "error": "response was not JSON"}
        return {"url": final_url, "http": status, "data": data}
    parser = Visible()
    parser.feed(body)
    terms = re.compile(r"37827|37860|pankajarm|Cameron-Lyons|queued|accepted|rejected|withdrawn|merged|checking|pending|agents on it now|nobody yet|math-fleet-w249|tharunekam", re.I)
    selected = set()
    for i,part in enumerate(parser.parts):
        if terms.search(part):
            selected.update(range(max(0,i-1),min(len(parser.parts),i+4)))
    return {"url": final_url, "http": status, "observations": [parser.parts[i][:320] for i in sorted(selected)][:60]}


def git(*args):
    return subprocess.check_output(["git", "-C", "upstream", *args], text=True).strip()


def pr_summary(number):
    call = subprocess.run(["gh","api",f"repos/lefttosolve2/open-math-agents/pulls/{number}"],
                          capture_output=True, text=True)
    if call.returncode:
        return {"pr":number,"error":call.stderr[:600]}
    p = json.loads(call.stdout)
    return {"pr":number,"state":p["state"],"merged":p["merged"],"merged_at":p["merged_at"],
            "head":p["head"]["sha"],"base_branch":p["base"]["ref"],"merge_commit_sha":p["merge_commit_sha"],
            "author":p["user"]["login"],"html_url":p["html_url"]}


def main():
    proof_objects = {}
    base = None
    if Path("upstream/.git").is_dir():
        base = git("rev-parse", "HEAD")
        for path in PATHS:
            listed = git("ls-tree", base, "--", path)
            proof_objects[path] = listed.split()[2] if listed else None
    query = parse.urlencode({"view":"earliest","paths":",".join(PATHS)})
    receipt = {
        "observed_at":datetime.now(timezone.utc).isoformat(),
        "run":int(os.environ["GITHUB_RUN_ID"]),
        "workflow_commit":os.environ["GITHUB_SHA"],
        "canonical_base":base,
        "canonical_proof_blobs":proof_objects,
        "signed_queue":public_page("/api/queue?"+query,True),
        "pending":public_page("/api/pending?"+query+"&by=tharunekam",True),
        "public_receipt_pages":{str(n):public_page("/r/"+str(n),True) for n in [37827,37860]},
        "tableaux_desk":public_page("/p/mo-270482"),
        "original_fleet_prs":[pr_summary(n) for n in [177886,179310,179759,193210,193849]],
        "earlier_tableaux_filing":pr_summary(198229),
    }
    out = Path("receipt.json")
    serialized = json.dumps(receipt,indent=2,ensure_ascii=False)
    serialized = re.sub(r"(?i)\b[0-9a-f]{8}-(?:[0-9a-f]{4}-){3}[0-9a-f]{12}\b", "[identifier omitted]", serialized)
    out.write_text(serialized+"\n",encoding="utf-8")
    print("Canonical revision",base,"proof objects",proof_objects)
    for key in ["signed_queue","pending"]:
        data=receipt[key]
        print(key, data.get("http"), data.get("data",{}).get("earliest"))
    for p in receipt["original_fleet_prs"]:
        print("Pull",p["pr"],p.get("state"),p.get("merged_at"),p.get("error",""))
    print("Receipt saved",out.stat().st_size)


if __name__=="__main__":
    main()
