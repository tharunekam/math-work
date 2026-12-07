"""Assemble the 78 ordinary-kernel catalogue theorems into the seven-site exclusion."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

here = Path(__file__).resolve().parent
parser = ArgumentParser(description=__doc__)
parser.add_argument("build", type=Path)
parser.add_argument("compiler", type=Path)
parser.add_argument("receipt", type=Path)
parser.add_argument("--restore-run", type=int, help="Restore the 72 complement sources from this original run before another join.")
parser.add_argument("--archives-only", action="store_true", help="Verify and extract all 78 sources, then return.")
args = parser.parse_args()
build = args.build.resolve()
lean = args.compiler.resolve()
out = args.receipt.resolve()
out.mkdir(parents=True, exist_ok=True)
if not args.archives_only:
    assert (build/"SevenJoint.olean").is_file()
else:
    build.mkdir(parents=True, exist_ok=True)
version = subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
manifest = json.loads((here/"complete-sources.json").read_bytes())
records = {r["core"]:r for r in manifest["rows"]}
pilots = {2457,3276,1635,1638,3267,679}
assert len(records)==78 and pilots <= records.keys()
repo = os.environ["GITHUB_REPOSITORY"]
native_run = int(os.environ["GITHUB_RUN_ID"])
standard = {"propext","Classical.choice","Quot.sound"}

def github(path):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{repo}/{path}"]))

def digest_file(path):
    h=sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(1<<20):h.update(chunk)
    return h.hexdigest()

def assets(run):
    result = {}
    page = 1
    while True:
        rows = github(f"actions/runs/{run}/artifacts?per_page=100&page={page}")["artifacts"]
        for row in rows:
            if row.get("expired"):continue
            match = re.fullmatch(r"six-source-catalogue-(\d+)-([0-9a-f]{40})",row["name"])
            if not match:continue
            core = int(match[1])
            assert core not in result and row["workflow_run"]["id"]==run
            assert row["workflow_run"]["head_sha"]==match[2]
            result[core] = row
        if len(rows)<100:return result
        page += 1

inputs = []
for run in [47802978888,args.restore_run or native_run]:
    wanted = pilots if run==47802978888 else set(records)-pilots
    available=assets(run)
    missing=sorted(wanted-available.keys())
    if missing:raise RuntimeError(f"Run {run} is missing checked source archives for {missing}")
    inputs.extend((core,run,available[core]) for core in sorted(wanted))

verified=[]
for core,run,asset in inputs:
    key="FibreC"+str(core)+"Physical"
    with TemporaryDirectory(dir=out) as temp:
        archive=Path(temp)/"objects.zip"
        with archive.open("wb") as sink:
            subprocess.run(["gh","api",f"repos/{repo}/actions/artifacts/{asset['id']}/zip"],stdout=sink,check=True)
        hexdigest=digest_file(archive)
        assert archive.stat().st_size==asset["size_in_bytes"] and asset["digest"]=="sha256:"+hexdigest
        with ZipFile(archive) as z:
            assert z.testzip() is None
            names={Path(entry).name:entry for entry in z.namelist() if not entry.endswith("/")}
            assert len(names)==len([n for n in z.namelist() if not n.endswith("/")])
            meta=json.loads(z.read(names[key+"-receipt.json"]))
            info=meta["case"]
            assert meta["exit_status"]==0 and str(meta["run"])==str(run)
            assert meta["source"]==asset["workflow_run"]["head_sha"] and meta["compiler"]==version
            assert info["core"]==core and info["module"]==key and info["demand"]==21
            spec=records[core]
            assert info["certificate_sha256"]==spec["sha256"] and info["formula_sha256"]==spec["cnf_sha256"]
            assert info["resolutions"]==spec["resolutions"] and info["derived_rows"]==spec["derived"]
            theorem="Erdos142Interval90.FibreC"+str(core)+".alternatives"
            assert set(meta["axioms"])=={theorem} and not set(meta["axioms"][theorem])-standard
            for ext in [".lean",".olean"]:
                assert sha256(z.read(names[key+ext])).hexdigest()==meta[ext[1:]+"_sha256"]
            for name,entry in names.items():
                if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.lean|\.olean(?:\.[A-Za-z0-9_-]+)?)",name):continue
                target=build/name
                with z.open(entry) as reader:
                    if target.exists():
                        actual=sha256()
                        while chunk:=reader.read(1<<20):actual.update(chunk)
                        if actual.hexdigest()!=digest_file(target):
                            raise RuntimeError("Imported module differs between original archives: "+name)
                    else:
                        with target.open("wb") as sink:shutil.copyfileobj(reader,sink)
        verified.append({"core":core,"run":run,"artifact":asset["id"],"archive_sha256":hexdigest,
                         "source_sha256":meta["lean_sha256"],"object_sha256":meta["olean_sha256"],"axioms":meta["axioms"]})
        (out/"loaded-catalogues.json").write_text(json.dumps(verified,indent=2)+"\n")
assert len(verified)==78
if args.archives_only:
    raise SystemExit(0)
source=here/"SevenComplete.lean"
shutil.copyfile(source,build/source.name)
command=[str(lean),"-j1","-DwarningAsError=true","-o","SevenComplete.olean",source.name]
with (out/"stdout.log").open("wb") as sink:
    ret=subprocess.run(command,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),stdout=sink,stderr=subprocess.STDOUT)
text=(out/"stdout.log").read_text()
print(text,flush=True)
assert ret.returncode==0 and not re.search(r"(?m)\b(error|warning):|sorryAx",text)
declaration="Erdos142Interval90.SevenProjection.exclude_all_seven"
matches=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
assert len(matches)==1 and matches[0][0]==declaration
used=[x.strip() for x in matches[0][1].split(",") if x.strip()]
assert not set(used)-standard
report={"command":command,"compiler":version,"exit_status":0,"run":native_run,"worker":os.environ["GITHUB_SHA"],
        "source_sha256":digest_file(source),"object_sha256":digest_file(build/"SevenComplete.olean"),
        "stdout_sha256":digest_file(out/"stdout.log"),"axioms":{declaration:used},"sources":len(verified),
        "children":224,"remaining_physical_pairs":257}
(out/"joint.json").write_text(json.dumps(report,indent=2)+"\n")
