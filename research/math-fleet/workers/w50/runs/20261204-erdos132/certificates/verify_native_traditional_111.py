"""Verify the twelve immutable numeric archives and test a traditional Lean import natively."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from zipfile import ZipFile

PACKET = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates")
RUN = 47557699978
SOURCE = "385499fdce772ede8df7d08b1eae1c8d809a4dc8"
SOURCE_MAP = "cebd131e68951572f13020904c48f174621c4841c7bd151ed62c853cdd7af23c"


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def download(root, info):
    asset = info["asset"]
    api = "repos/tharunekam/math-work/actions/artifacts/" + str(asset["id"])
    metadata = json.loads(subprocess.check_output(["gh","api",api]))
    expected = asset["sha256"]
    if (metadata["expired"] or metadata["name"] != asset["name"] or metadata["workflow_run"]["id"] != RUN
            or metadata["workflow_run"]["head_sha"] != SOURCE or metadata["digest"] != "sha256:"+expected):
        raise ValueError("producer metadata differs: " + asset["name"])
    out = root/asset["name"]
    out.mkdir()
    zipped = out/"source.zip"
    with zipped.open("wb") as f:
        subprocess.run(["gh","api",api+"/zip"],check=True,stdout=f)
    if digest(zipped) != expected or zipped.stat().st_size != asset["bytes"]:
        raise ValueError("verified producer ZIP differs: " + asset["name"])
    with ZipFile(zipped) as z:
        keys=z.namelist()
        if len(keys) != len(set(keys)):
            raise ValueError("duplicate numerical ZIP entries")
        for name in keys:
            if not re.fullmatch(r"(?:[A-Z][A-Za-z0-9]*\.(?:olean(?:\.(?:server|private))?|ir(?:\.(?:server|private|sig))?|log|checked\.json)|private-[0-9]+-[0-9]+-closure\.json|kernel-[0-9]+\.log)",name):
                raise ValueError("unexpected numeric ZIP entry: "+name)
            with z.open(name) as src,(out/name).open("xb") as target:
                shutil.copyfileobj(src,target)
    zipped.unlink()
    print(asset["name"],expected,"verified",flush=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    workspace=Path(os.environ["GITHUB_WORKSPACE"])
    producer=workspace/"producer"
    proof=workspace/"verified"
    shards=workspace/"shards"
    shards.mkdir()
    receipt=workspace/"records"/PACKET/"receipts"/"traditional-private-shards.json"
    record=json.loads(receipt.read_bytes())
    if (record["run"] != RUN or record["producer"] != SOURCE or len(record["intervals"]) != 12
            or record["total_checked_private_modules"] != 1955):
        raise ValueError("incomplete verified producer inventory")
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(lambda row: download(shards,row),record["intervals"]))
    script=producer/PACKET/"restore_retained_private_from_git.py"
    version=subprocess.check_output(["lean.exe","--version"],text=True).strip()
    print(version,flush=True)
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unexpected native kernel")
    command=[sys.executable,str(script),"join",str(proof),"--shards",str(shards),"--compiler",shutil.which("lean.exe")]
    subprocess.run(command,cwd=producer,check=True)
    final=json.loads((proof/"traditional-release.json").read_bytes())
    sources=final["private_source_sha256"]
    canonical=json.dumps(sources,sort_keys=True,separators=(",",":")).encode("ascii")
    if (final["source_commit"] != SOURCE or len(sources) != 1955 or hashlib.sha256(canonical).hexdigest() != SOURCE_MAP
            or final["private_grade"]["exit"] or not final["private_grade"]["audit"].startswith("Axiom audit passed")):
        raise ValueError("unexpected native ordinary-import result")
    for i in range(5359,5470):
        if "ProjectionR"+str(i)+".olean" not in final["import_sha256"]:
            raise ValueError("absent necessary private root")
    print("All 1955 Linux-graded private source hashes, 111 roots and the original universal classifier"
          " agree with the Windows ordinary import, exit status 0",flush=True)


if __name__=="__main__":
    main()
