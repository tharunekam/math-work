"""Read the live intake and authenticate W406's three unblocked stock certificates."""
import concurrent.futures
import datetime
import hashlib
import json
import pathlib
import subprocess
import urllib.parse
import urllib.request

BASE = "70391892df8e7e832a38acc69b5d58a4bd94b674"
PARENT = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean"
PARENT_BLOB = "a85f570615805b4f734d39b1c2969d3d8f81d114"
ENTRIES = [
  {
    "path": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean",
    "blob": "049dd83f2080dd07546aec48ba77b7259a2de43b",
    "source": "verification/oma-publication/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean",
    "sha256": "74b7a2a2d1067c73b98a76b37575b2b42bd175c779c04d5f9e07c951598f5647",
    "receipt": "verification/oma-publication/receipts/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.json",
    "receipt_sha256": "738acdbad3db004fef184a9ef242ea4b8803824d4a427141ffa90285566621f3"
  },
  {
    "path": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean",
    "blob": "bb6e3f84d4eed5d40d76adc8046c7027f6a8ed78",
    "source": "verification/oma-publication/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean",
    "sha256": "eb9dbe3b31e002b5fc63f9c20fe5e74fcefe20a34fe93c62f39326cb397ba58a",
    "receipt": "verification/oma-publication/receipts/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.json",
    "receipt_sha256": "de2e9b01255776fcb46b09097681097c0c0d526d9cd7765033b83ea0ba7b89b6"
  },
  {
    "path": "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean",
    "blob": "1ce2e027d15076584ddcfa6f388426afd6daffd3",
    "source": "verification/oma-publication/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean",
    "sha256": "78dcd5b35fe3022a4f1dea33ae691b3ca3e476079c5d5e630e8f6123f9052bb1",
    "receipt": "verification/oma-publication/receipts/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.json",
    "receipt_sha256": "bfb1895bf2828237100b54716f762c3a8e2fc74c0dd5752ff693ac04a8f2a374"
  }
]
OUT = pathlib.Path("result")
OUT.mkdir(exist_ok=True)

def read(url):
    req = urllib.request.Request(url, headers={"User-Agent":"open-math-fleet-public-priority"})
    with urllib.request.urlopen(req, timeout=60) as response:
        return json.load(response)

def write(name, data):
    (OUT / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

def site(item):
    name, route = item
    url = "https://www.lefttosolve.com/api/" + route
    body = read(url)
    if name.startswith("desk-"):
        assert body["id"] == name[5:]
        summary = {k:body.get(k) for k in ("id","solved","refuted","blocked","liveAgents")}
    else:
        assert isinstance(body["earliest"],dict)
        summary = {k:body[k] for k in ("live","earliest","other","asOf","listedFrom") if k in body}
    write(name+".json", {"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"url":url,"data":body})
    print(name, json.dumps(summary,ensure_ascii=False), flush=True)

def git(*args):
    return subprocess.check_output(["git","-C","canonical",*args], text=True).strip()

def main():
    paths = [e["path"] for e in ENTRIES]
    assert git("rev-parse","HEAD") == BASE
    assert git("rev-parse",f"HEAD:{PARENT}") == PARENT_BLOB
    for e in ENTRIES:
        assert not git("ls-tree","HEAD","--",e["path"])
        src=pathlib.Path("publisher")/e["source"]
        raw=src.read_bytes()
        rc=(pathlib.Path("publisher")/e["receipt"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==e["sha256"]
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==e["blob"]
        assert hashlib.sha256(rc).hexdigest()==e["receipt_sha256"]
        verdict=json.loads(rc)
        assert verdict["ok"] and verdict["verdict"]=="accepted" and not verdict["errors"]
        assert verdict["prerequisite"]==PARENT and verdict["file"]==e["path"]
        print("STOCK",e["path"],e["blob"],verdict["theorem"],flush=True)
    write("canonical-and-accepted-inputs.json",{"base":BASE,"parent":PARENT,"parent_blob":PARENT_BLOB,"files":ENTRIES})
    opts={"view":"earliest","paths":",".join(paths)}
    lookups=[("signed","queue?"+urllib.parse.urlencode(opts))]
    for by in ("tharunekam","longvvy"):
        lookups.append(("public-excluding-"+by,"pending?"+urllib.parse.urlencode(dict(opts,by=by))))
    for p in paths:
        node=p.split("/",1)[1][:-5]
        # For a proposed reduction, the desk is the registered parent problem.
        if p.startswith("reductions/"):
            node=node.rsplit(".",1)[0]
        lookups.append(("desk-"+node,"problems/"+node))
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(site,lookups))

if __name__=="__main__":
    main()
