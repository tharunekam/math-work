"""Read the physical upstream directories and original filing-order services."""
import concurrent.futures
import datetime
import hashlib
import json
from pathlib import Path
import time
import urllib.parse
import urllib.request


base = Path(__file__).resolve().parent
def load(name):
    return json.loads((base / name).read_bytes())


pins = load("pins.json")
ready = load("ready.json")
for field, name in [("ready","ready.json"),("holds","batch-holds.json"),("publisher","oma_publish.py"),("proofLength","prooflen.py")]:
    data = (base/name).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\x00"+data).hexdigest() == pins[field], name
paths = [row["path"] for row in ready["files"]]
needed = set(paths) | {row.get("prerequisite_path") for row in ready["files"]}
api = "https://api.github.com/repos/lefttosolve2/open-math-agents"
def get(url):
    for attempt in range(3):
        try:
            request = urllib.request.Request(url, headers={"User-Agent":"open-math-verified-publisher-review","Accept":"application/json"})
            with urllib.request.urlopen(request, timeout=55) as result:
                assert result.status == 200
                raw = result.read()
            return json.loads(raw), hashlib.sha256(raw).hexdigest()
        except (OSError, ValueError):
            if attempt == 2:
                raise
            time.sleep(1+attempt)


def filing(params):
    view, author, some = params
    query = {"view":"earliest","paths":",".join(some)}
    if author:
        query["by"] = author
    url = "https://www.lefttosolve.com/api/" + view + "?" + urllib.parse.urlencode(query)
    result, digest = get(url)
    assert isinstance(result["earliest"],dict) and set(result["earliest"]) <= set(some)
    if view == "queue":
        assert result["enabled"] and result["live"]
    return dict(view=view, by=author, paths=some, url=url, answer=result, sha256=digest,
        readAt=datetime.datetime.now(datetime.timezone.utc).isoformat())


def physical():
    commit, _ = get(api+"/git/commits/"+pins["canonical"])
    assert commit["sha"] == pins["canonical"]
    root, _ = get(api+"/git/trees/"+commit["tree"]["sha"])
    assert not root["truncated"]
    def directory(row):
        tree, digest = get(api+"/git/trees/"+row["sha"])
        assert not tree["truncated"] and tree["sha"] == row["sha"]
        dr = row["path"]
        return dict(directory=dr, sha=tree["sha"], amount=len(tree["tree"]), rawSha256=digest,
                    hits={dr+"/"+f["path"]:f["sha"] for f in tree["tree"] if dr+"/"+f["path"] in needed})
    inputs = [r for r in root["tree"] if r["path"] in ("proofs","reductions","statements")]
    assert len(inputs) == 3
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        trees = list(pool.map(directory, inputs))
    (base/"directories.json").write_text(json.dumps(trees,indent=2)+"\n")
    print("canonical",[(r["directory"],r["amount"]) for r in trees],flush=True)


def services():
    specs = [(v,by,paths[i:i+12]) for i in range(0,len(paths),12) for v,by in [
        ("queue",None),("pending","tharunekam"),("pending","lefttosolve2"),("pending","longvvy")]]
    with concurrent.futures.ThreadPoolExecutor(max_workers=7) as pool:
        responses = list(pool.map(filing,specs))
    (base/"filings.json").write_text(json.dumps(responses,indent=2)+"\n")
    print("filings",len(responses),len(paths),"paths",flush=True)


with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    for done in concurrent.futures.as_completed([pool.submit(physical),pool.submit(services)]):
        done.result()
