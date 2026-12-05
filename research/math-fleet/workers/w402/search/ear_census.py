"""Verify the shortest-path ear matchings for distances two through five."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

from stream_certificate import verify_archive


def census(root):
    root.mkdir(exist_ok=True,parents=True)
    tools=Path(__file__).resolve().parent
    pairs=[(d,m) for d in (2,3,4,5) for m in range(1<<d) if not m & (m<<1)]
    # First assess the cases with the largest number of free attachments.
    pairs.sort(key=lambda pair:(pair[1].bit_count(),-pair[0],pair[1]))
    manifest = root/"manifest.json"
    previous = json.loads(manifest.read_bytes()) if manifest.exists() else []
    completed = {(r["distance"],r["ear_mask"]):r for r in previous}
    records=[]
    for d,m in pairs:
        folder=root/f"d{d}-m{m}"
        pilot=root.parent/f"ears-d{d}-m{m}"
        if (pilot/"certificate.json.gz").exists():
            folder=pilot
        archive=folder/"certificate.json.gz"
        while not archive.exists():
            while shutil.disk_usage(root).free<4*1024*1024:
                time.sleep(10)
            cmd=[sys.executable,str(tools/"chunked_search.py"),"21",str(folder),
                 "--distance",str(d),"--ears",str(m),"--minutes","12"]
            run=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if run.returncode not in (0,2,-9,137) and "No space left on device" not in run.stdout:
                raise RuntimeError(run.stdout[-1800:])
        old = completed.get((d,m))
        if old:
            source = root/old["source"]
            if source.exists():
                with gzip.open(source,"rb") as src:
                    actual=hashlib.file_digest(src,"sha256").hexdigest()
                with gzip.open(archive,"rb") as src:
                    cert=hashlib.file_digest(src,"sha256").hexdigest()
                if actual==old["source_sha256"] and cert==old["certificate_sha256"]:
                    records.append(old)
                    continue
        checked=verify_archive(archive)
        status=json.loads((folder/"status.json").read_bytes())
        assert checked["ear_mask"]==m and checked["distance"]==d
        assert all(checked[k]==status[k] for k in ("rows","sha256","witnesses"))
        name=f"EarDistance{d}Mask{m}.lean.gz"
        source=root/name
        staged=source.with_name(source.stem+".pending.gz")
        while True:
            run=subprocess.run([sys.executable,str(tools/"compact_local.py"),str(archive),str(staged)],
                               text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if run.returncode == 0:
                staged.replace(source)
                break
            if "No space left on device" not in run.stdout:
                raise RuntimeError(run.stdout[-1500:])
            staged.unlink(missing_ok=True)
            time.sleep(15)
        encoding=json.loads(run.stdout)
        for part in folder.glob("part-*.jsonl.gz"):
            part.unlink()
        records.append({"distance":d,"ear_mask":m,"rows":checked["rows"],"certificate":str(archive),
                        "certificate_sha256":checked["sha256"],"source":name,
                        "source_sha256":encoding["sha256"],"source_bytes":encoding["bytes"]})
        temp=root/"manifest.tmp"
        temp.write_text(json.dumps(records,indent=2)+"\n")
        temp.replace(root/"manifest.json")
        print(d,m,checked["rows"],encoding["bytes"],flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    args=parser.parse_args()
    census(args.folder)
