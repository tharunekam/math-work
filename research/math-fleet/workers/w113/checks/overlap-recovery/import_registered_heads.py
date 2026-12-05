"""Import the source of the registered metadata recovery action before reading Git trees."""
import hashlib
import io
import json
import lzma
from pathlib import Path
import re
import sys
import urllib.request
import zipfile
from complete_coverage import EXPECTED_ORIGINAL, SAFE_REPO, SHA

RUN=47526335845
TRIGGER="773d66c0cf54c6501c4d267f1e764a806140d0b2"
NAME="w113-registered-head-identities-"+TRIGGER

def load(artifact_file, previous_zip, target, seed):
    meta=json.loads(artifact_file.read_bytes())
    if (meta["name"],meta["workflow_run"]["id"],meta["workflow_run"]["head_sha"])!=(NAME,RUN,TRIGGER):
        raise ValueError("unrelated PR metadata artifact")
    size=meta["size_in_bytes"]
    if not 0 < size < 5_000_000:
        raise ValueError("unexpected registered metadata archive size")
    url=f'https://nightly.link/tharunekam/math-work/actions/artifacts/{int(meta["id"])}.zip'
    with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"W113-proof-tree-recovery"}),timeout=60) as res:
        b=res.read(size+1)
    if len(b)!=size or "sha256:"+hashlib.sha256(b).hexdigest()!=meta["digest"]:
        raise ValueError("incorrect original head metadata archive")
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        if z.namelist()!=["remaining-heads.json"] or z.testzip() is not None:
            raise ValueError("incorrect original head metadata layout")
        data=json.loads(z.read("remaining-heads.json"))
    earlier_bytes=previous_zip.read_bytes()
    if hashlib.sha256(earlier_bytes).hexdigest()!=EXPECTED_ORIGINAL:
        raise ValueError("incorrect ancestor tree audit")
    with zipfile.ZipFile(io.BytesIO(earlier_bytes)) as z:
        earlier={json.loads(s)["pr"] for s in lzma.decompress(z.read("scanned-heads.jsonl.xz")).splitlines()}
    if any(int(k) in earlier or row["pr"]!=int(k) or not SHA.fullmatch(row["head"]) or not SAFE_REPO.fullmatch(row.get("repository") or "") for k,row in data.items()):
        raise ValueError("invalid source recovery target")
    if len(data)>260:
        raise ValueError("source recovery outside registered population")
    seed_rows=json.loads(seed.read_bytes())
    for k in data.keys() & seed_rows.keys():
        old=seed_rows[k]
        if (old["head"],old["repository"])!=(data[k]["head"],data[k]["repository"]):
            raise ValueError(f"changed staged PR head {k}")
    target.mkdir(exist_ok=True,parents=True)
    (target/"registered-metadata-original.zip").write_bytes(b)
    (target/"registered-metadata.json").write_text(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n")
    print(len(data),"authenticated remaining immutable head identities, original artifact",meta["id"])

if __name__=="__main__":
    load(*(Path(x) for x in sys.argv[1:]))
