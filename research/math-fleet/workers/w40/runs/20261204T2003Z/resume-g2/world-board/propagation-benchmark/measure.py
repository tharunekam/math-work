"""Compare the original and arity-specialized propagation on exactly the same physical W40 stages."""
from hashlib import sha256
from io import BytesIO
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from urllib.request import Request, urlopen
from zipfile import ZipFile

SEED = (15911138037, 47470385112, "b219eef8e541e3ce68731283cb2e275f835088845d028c551c6b3fec7c45d9f0")
JOINT = (15910664486, 47470724815, "a169763e49549254710e2db9c2fa0b441cb2cececf15009756fc9cf84f726e16")
CANDIDATE = "6b0fab7bdc91841539cc22f3f4564be4a537b9fb66824adea6ab962a23373bc7"
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PROBLEM = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean"
HERE = Path(__file__).resolve().parent


def get(aid, suffix):
    req = Request(f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{aid}{suffix}",
                  headers={"User-Agent":"W40-propagation-benchmark"})
    req.add_unredirected_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    with urlopen(req, timeout=120) as stream:
        return stream.read()


def restore(spec, path, selected):
    aid, run_id, wanted = spec
    meta = json.loads(get(aid, ""))
    if meta["digest"] != "sha256:"+wanted or meta["workflow_run"]["id"] != run_id:
        raise ValueError("Unexpected proof artifact")
    data = get(aid, "/zip")
    if sha256(data).hexdigest() != wanted or len(data) != meta["size_in_bytes"]:
        raise ValueError("Wrong binary archive")
    seen = set()
    with ZipFile(BytesIO(data)) as bundle:
        for entry in bundle.infolist():
            name = Path(entry.filename).name
            if re.fullmatch(r"[A-Za-z0-9_]+\.olean",name) and selected(name):
                if name in seen:
                    raise ValueError("Duplicate Lean object")
                seen.add(name)
                (path/name).write_bytes(bundle.read(entry))


def main():
    out = Path(sys.argv[1]).resolve()
    deps = out / "deps"
    deps.mkdir(parents=True, exist_ok=True)
    lean = sys.argv[2]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if VERSION not in version:
        raise ValueError("Incorrect Lean version")
    restore(SEED,deps,lambda name: name != "DisjointInitial.olean")
    restore(JOINT,deps,lambda name: name == "DisjointInitial.olean")
    source = lzma.decompress((HERE.parent/"combined-certificate"/(PROBLEM+".xz")).read_bytes())
    if sha256(source).hexdigest() != CANDIDATE:
        raise ValueError("Incorrect geometric source")
    src=source.decode()
    end="end W40DisjointInitial\n"
    first=src.index(end,src.index("namespace W40DisjointInitial\n"))+len(end)
    marker="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"
    cut=src.index(marker+"def b7 :=",first)
    body=src[first:cut]+"end W40WaveTape\n"
    old_exp="sweep ((W40RiceTape.span page length).map read) mask old.val"
    old_rewrite="rw [← new.property]"
    if body.count(old_exp)!=1 or body.count(old_rewrite)!=1:
        raise ValueError("Unrecognized original propagation proof")
    records={}
    env=dict(os.environ,LEAN_PATH=str(deps))
    def check(label, wd, args, ax=None):
        cmd=[lean]+args
        start=time.monotonic()
        tmp=wd/(label+".timing")
        proc=subprocess.run(["/usr/bin/time","-v","-o",str(tmp)]+cmd,cwd=wd,env=env,text=True,capture_output=True)
        timing=tmp.read_text()
        rss=int(re.search(r"Maximum resident set size \(kbytes\): (\d+)",timing)[1])
        r={"args":args,"exit":proc.returncode,"stdout":proc.stdout,"stderr":proc.stderr,
           "seconds":round(time.monotonic()-start,3),"max_rss_kib":rss}
        records[label]=r
        print("W40_PROPAGATION_STEP="+json.dumps({label:r}),flush=True)
        if proc.returncode or proc.stderr or "warning:" in proc.stdout or "sorryAx" in proc.stdout or (ax and ax not in proc.stdout):
            raise ValueError("Failed "+label)
        return r
    for name in ["TrieUpdate","TrieFastSweep"]:
        shutil.copyfile(HERE.parent/"trie"/(name+".lean"),deps/(name+".lean"))
        check(name,deps,["-j1","-o",name+".olean",name+".lean"])
    fast=body.replace(old_exp,"W40TrieFastSweep.sweepFast"+old_exp[len("sweep"):]).replace(old_rewrite,"rw [← new.property,W40TrieFastSweep.sweepFast_eq]")
    # Both arms import the same proof dependencies, use a fresh process and elaborate identical genuine stages 1..6.
    for label, source_body in [("original",body),("specialized",fast)]:
        wd=out/label
        wd.mkdir(exist_ok=True)
        (wd/"Probe.lean").write_text("import DisjointInitial\nimport TrieFastSweep\n"+source_body+"#print axioms W40WaveTape.b6\n")
        check(label,wd,["-j1","-s","131072","-o","Probe.olean","Probe.lean"],"W40WaveTape.b6")
    rec={"source_sha256":CANDIDATE,"seeds":[SEED,JOINT],"segments":6,"visits":1440,"lean":version,
         "head":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"measurements":records}
    (out/"result.json").write_text(json.dumps(rec,indent=2)+"\n")
    print("W40_PROPAGATION_RESULT="+json.dumps(rec,separators=(",",":")),flush=True)


if __name__=="__main__":
    main()
