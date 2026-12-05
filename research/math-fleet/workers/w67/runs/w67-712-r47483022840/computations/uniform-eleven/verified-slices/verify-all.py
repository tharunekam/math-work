"""Run the complete finite census and retain code, outputs, and exact tool versions."""
import datetime
import gzip
import hashlib
import json
import pathlib
import resource
import subprocess
import sys
import tempfile
import time

def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(("blob "+str(len(x))+"\0").encode()+x).hexdigest()
def step(cmd, data=None):
    t=time.perf_counter()
    run=subprocess.run(cmd,input=data,capture_output=True)
    elapsed=time.perf_counter()-t
    assert run.returncode==0,(cmd,run.returncode,run.stderr.decode())
    records.append({"argv":cmd,"exit":run.returncode,"stderr":run.stderr.decode(),
                    "stdout_bytes":len(run.stdout),"stdout_sha256":sha(run.stdout),"seconds":round(elapsed,4)})
    return run.stdout
p=pathlib.Path(".")
records=[]
with tempfile.TemporaryDirectory(dir=p) as d:
    temp=pathlib.Path(d)
    one=str(temp/"outgoing");two=str(temp/"refute-one-more")
    step(["g++","-O3","-std=c++20","outgoing.cpp","-o",one])
    step(["g++","-O3","-std=c++20","refute-one-more.cpp","-o",two])
    inputs=step([sys.executable,"make-input.py","order11.json.gz"])
    inp=temp/"inputs.txt";inp.write_bytes(inputs)
    rows=step([one],inputs)
    table=temp/"rows.tsv";table.write_bytes(rows)
    assert rows==gzip.decompress((p/"ordinary11-max-arcs-colex.tsv.gz").read_bytes())
    binary=step([two,str(inp),str(table)])
    witness=step([sys.executable,"check-rows.py","order11.json.gz",str(table)])
out={"scope":"All families of the pinned complete ordinary eleven-colour roster at 101/102 edges; small-E counting inequality verified independently.",
     "timestamp_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
     "cpp":subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
     "python":sys.version,"peak_child_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
     "rows_gzip":{"bytes":(p/"ordinary11-max-arcs-colex.tsv.gz").stat().st_size,
                  "sha256":sha((p/"ordinary11-max-arcs-colex.tsv.gz").read_bytes()),
                  "git_blob":blob((p/"ordinary11-max-arcs-colex.tsv.gz").read_bytes())},
     "source_roster_git":blob((p/"order11.json.gz").read_bytes()),
     "commands":records,"refutation":json.loads(binary),"readback":json.loads(witness)}
print(json.dumps(out,indent=2))
