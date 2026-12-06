"""Check every worker's claim and state and all released paths at one upstream commit."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

WORK = "https://github.com/tharunekam/math-work.git"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
TARGETS = ("mo-151173", "mo-259626", "Erdos50.erdos_50", "oeis-a085807", "oeis-a392775", "mo-207565", "oeis-a234308", "oeis-a237016", "oeis-a253176", "mo-376777", "arxiv-2208.02623", "mo-111827", "mo-319167", "mse-3336724", "oeis-a124161", "oeis-a151413", "mo-353694", "mo-435681", "mo-369917", "mo-500554", "mo-373013", "mo-70379", "mse-3099983", "mse-4564628", "mo-479419", "mo-348005", "mse-3450481", "mo-516909", "mo-429053", "oeis-a060394")

def git(repo, *args, payload=None):
    return subprocess.run(["git","-C",str(repo),*args],input=payload,check=True,
                          stdout=subprocess.PIPE,timeout=240).stdout

def lookup(repo, ref, paths):
    records = {}
    for node in git(repo,"ls-tree","-z","-r",ref,"--",*paths).split(b"\0"):
        if node:
            meta, name = node.split(b"\t",1)
            records[name.decode()] = meta.split()[2].decode()
    return records

def read_pinned_blob(item):
    """Read the exact file from its scanned commit and verify the Git blob identity."""
    oid, (commit, path) = item
    url = f"https://raw.githubusercontent.com/tharunekam/math-work/{commit}/{quote(path)}"
    request = Request(url, headers={"User-Agent": "math-work-worker-audit"})
    for attempt in range(3):
        try:
            with urlopen(request, timeout=30) as response:
                data = response.read()
            break
        except HTTPError as error:
            if attempt == 2 or error.code not in (408, 429, 500, 502, 503, 504):
                raise
        except (URLError, TimeoutError):
            if attempt == 2:
                raise
        time.sleep(2 ** attempt)
    header = f"blob {len(data)}\0".encode()
    if hashlib.sha1(header + data).hexdigest() != oid:
        raise ValueError(f"Git blob mismatch at {commit}:{path}")
    return oid, data.decode("utf-8")


def main():
    with TemporaryDirectory() as tmp:
        repo=Path(tmp)
        git(repo,"init","--bare","--quiet")
        git(repo,"remote","add","work",WORK)
        git(repo,"-c","protocol.version=2","fetch","--no-tags","--depth=1","--filter=blob:none","work",
            "+refs/heads/research/math-fleet/w*:refs/scan/workers/w*",
            "refs/heads/main:refs/scan/intake","refs/heads/agent-operations:refs/scan/operations",
            "refs/heads/math-fleet-control:refs/scan/legacy")
        refs=git(repo,"for-each-ref","--format=%(refname:short) %(objectname)","refs/scan/workers").decode().splitlines()
        worker_files={}
        sources={}
        no_state=[]
        for entry in refs:
            ref, sha=entry.rsplit(" ",1)
            worker=ref.rsplit("/",1)[-1]
            if not worker.startswith("w") or not worker[1:].isdigit():
                continue
            base=f"research/math-fleet/workers/{worker}/"
            items=lookup(repo,sha,[base+"CLAIM.json",base+"STATE.json"])
            worker_files[worker]={"head":sha,"files":items}
            for path, oid in items.items():
                sources.setdefault(oid, (sha, path))
            if not items:
                no_state.append(worker)
        paths={"refs/scan/intake":"verification/oma-publication/ready.json",
               "refs/scan/operations":"research/agent-operations/CONTROL.json",
               "refs/scan/legacy":"research/math-fleet/CONTROL.json"}
        registry_oids={ref:lookup(repo,ref,[path])[path] for ref,path in paths.items()}
        for ref, oid in registry_oids.items():
            commit = git(repo, "rev-parse", ref).decode().strip()
            sources.setdefault(oid, (commit, paths[ref]))
        with ThreadPoolExecutor(max_workers=8) as pool:
            texts = dict(pool.map(read_pinned_blob, sources.items()))
        live={target:{worker:[p for p,oid in data["files"].items() if target.lower() in texts[oid].lower()]
                      for worker,data in worker_files.items() if any(target.lower() in texts[oid].lower() for oid in data["files"].values())}
              for target in TARGETS}
        registries={ref:{"blob":oid,"target_mentions":[target for target in TARGETS if target.lower() in texts[oid].lower()]} for ref,oid in registry_oids.items()}
        intake=json.loads(texts[registry_oids["refs/scan/intake"]])["files"]
        git(repo,"-c","protocol.version=2","fetch","--no-tags","--depth=1","--filter=blob:none",UPSTREAM,
            "refs/heads/main:refs/scan/upstream")
        upstream=git(repo,"rev-parse","refs/scan/upstream").decode().strip()
        received=lookup(repo,upstream,[e["path"] for e in intake])
        inventory=[{"path":e["path"],"source":e["blob"],"canonical":received.get(e["path"]),
                    "comparison":"MATCH" if received.get(e["path"])==e["blob"] else
                    "DIFFERENT" if e["path"] in received else "ABSENT"} for e in intake]
        doc={"time":datetime.now(timezone.utc).isoformat(),"canonical":upstream,
             "intake":git(repo,"rev-parse","refs/scan/intake").decode().strip(),"registry":registries,
             "exact_worker_mentions":live,"missing_claim_and_state":no_state,"workers":worker_files,
             "inventory":inventory}
        if len(worker_files)<2 or not inventory:
            raise ValueError("unexpected empty reference or intake list")
        output=Path("site-results");output.mkdir(exist_ok=True)
        (output/"worker-and-canonical.json").write_text(json.dumps(doc,indent=2)+"\n")
        print(json.dumps({k:v for k,v in doc.items() if k not in ("workers","inventory")}))
        print("CANONICAL_INTAKE_BEGIN")
        print(json.dumps(inventory))
        print("CANONICAL_INTAKE_END")
        print("Audited workers",len(worker_files))
if __name__=="__main__":
    main()
