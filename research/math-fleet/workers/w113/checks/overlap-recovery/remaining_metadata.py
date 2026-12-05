"""Read only the previously uninspected pull numbers of the frozen 6,208-PR census."""
import base64
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import sys
import time
import urllib.error
import urllib.request
import zipfile

REGISTERED_ZIP = "cfe83baef073d68db990524157af095436ae1caae2f1712c7e840edec8b239e1"
REGISTERED_CENSUS = "0f57613248959bf116f7d53e6c790f77d4eb399b8993273035c823d613db9565"
REGISTERED_LEDGER = "cddc73087c27c3b50e2f7731c6a45c954bc1c7840e39d7922bb87309034b77f6"

def read_number(n):
    u = f"https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/{n}"
    h = {"User-Agent":"W113-submission-tree-check", "Accept":"application/vnd.github+json",
         "Authorization":"Bearer " + os.environ["GH_TOKEN"], "X-GitHub-Api-Version":"2022-11-28"}
    for i in range(4):
        try:
            with urllib.request.urlopen(urllib.request.Request(u,headers=h),timeout=35) as r:
                data = json.load(r)
            break
        except (OSError, ValueError):
            if i == 3:
                raise
            time.sleep(2**i)
    head = data["head"]
    fork = head.get("repo") or {}
    r = {"pr":n,"head":head["sha"],"repository":fork.get("full_name"),"ref":head["ref"],
         "state":data["state"],"changed_files":data["changed_files"],"metadata_url":u}
    if data["number"]!=n or data["base"]["repo"]["full_name"]!="lefttosolve2/open-math-agents" or not re.fullmatch(r"[a-f0-9]{40}",r["head"]):
        raise ValueError(f"different PR identity for {n}")
    return r


def main(census, seed, out):
    out.mkdir(exist_ok=True,parents=True)
    original="https://nightly.link/tharunekam/math-work/actions/artifacts/15934813287.zip"
    with urllib.request.urlopen(original, timeout=50) as response:
        b=response.read()
    assert hashlib.sha256(b).hexdigest()==REGISTERED_ZIP
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        authenticated=lzma.decompress(z.read("scanned-heads.jsonl.xz"))
    assert hashlib.sha256(authenticated).hexdigest()==REGISTERED_LEDGER
    previous={json.loads(s)["pr"] for s in authenticated.splitlines()}
    raw=lzma.decompress(base64.b64decode(census.read_bytes()))
    assert hashlib.sha256(raw).hexdigest()==REGISTERED_CENSUS
    all_prs={int(r["pr"]) for r in csv.DictReader(io.StringIO(raw.decode()),delimiter="\t")}
    remaining=all_prs-previous
    assert len(remaining)==260 and len(previous)==5948
    known=json.loads(seed.read_bytes())
    for k, row in known.items():
        assert int(k) in remaining and row["pr"]==int(k) and re.fullmatch(r"[a-f0-9]{40}",row["head"])
    results=dict(known)
    with ThreadPoolExecutor(3) as pool:
        jobs={pool.submit(read_number,n):n for n in sorted(remaining-{int(k) for k in known})}
        for f in as_completed(jobs):
            n=jobs[f]
            try:
                results[str(n)]=f.result()
            except (OSError, KeyError, ValueError) as e:
                print("unretrieved",n,str(e),flush=True)
            (out/"remaining-heads.json").write_text(json.dumps(results,sort_keys=True,separators=(",",":"))+"\n")
    print("Bound", len(results), "of the 260 remaining PRs to their exact Git heads.",flush=True)
    if {int(k) for k in results}!=remaining:
        raise SystemExit(1)

if __name__=="__main__":
    main(*(Path(x) for x in sys.argv[1:]))
