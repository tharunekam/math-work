"""Grade the W50 deletion spectra and averaging bridge on exact committed Lean sources."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

phase, projectName, workName, receiptName = sys.argv[1:]
project = Path(projectName).resolve()
work = Path(workName).resolve()
receipt = Path(receiptName).resolve()
work.mkdir(parents=True, exist_ok=True)
receipt.mkdir(parents=True, exist_ok=True)
packet = Path(__file__).resolve().parent
evidence = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=packet,text=True).strip())
proofs = [["CollinearRare","research/math-fleet/workers/w50/runs/20261204-erdos132/lines/CollinearRare.lean","3920f61b39b145931c9e76db3d8e2dde0219bb7c"],["FrequencyBudget","research/math-fleet/workers/w50/runs/20261204-erdos132/finite/FrequencyBudget.lean","f058e82d8c5601ea009ea224acd46926295739e0"],["OddRareMass","research/math-fleet/workers/w50/runs/20261204-erdos132/finite/OddRareMass.lean","bdb611273bb2ef9154a5024b44f8da9b807dc7c2"],["ScarceColourCover","research/math-fleet/workers/w50/runs/20261204-erdos132/finite/ScarceColourCover.lean","cdc05dce471ea55cefafaf82597f6b61483fed73"],["OddScarceCore","research/math-fleet/workers/w50/runs/20261204-erdos132/finite/OddScarceCore.lean","ee37407ba013246eb137e4778842a049386c2e82"],["ThirteenFrequency","research/math-fleet/workers/w50/runs/20261204-erdos132/finite/ThirteenFrequency.lean","43822f2007a50882ffe4b6d5e3d3ea240adffa3f"]]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git(cwd,*args):
    return subprocess.check_output(["git",*args],cwd=cwd)

def frozen(name, path, expected=None):
    blob = git(evidence,"rev-parse","HEAD:"+path).decode().strip()
    if expected is not None:
        assert blob == expected, (name,blob,expected)
    return git(evidence,"cat-file","blob",blob)

compiled = {
    "arithmetic": ["SixColourWords","DeletionAverages"],
    "physical": ["OMAStatements/S_erdos_132",*[p[0] for p in proofs],"DeletionMeanTransfer","DeletionAverages","CanonicalDeletionObstruction"]
}
assert phase in compiled
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",
    *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))]))
version = subprocess.check_output(["lean","--version"],env=env,text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert git(project,"rev-parse","HEAD").decode().strip()=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
if phase == "physical":
    assert git(project/".lake/packages/mathlib","rev-parse","HEAD").decode().strip()=="0df444a360eaa60ab8c11dca51a86af692955474"
sources={p[0]:frozen(*p) for p in proofs} if phase=="physical" else {}
for name in ["SixColourWords","DeletionAverages","DeletionMeanTransfer","CanonicalDeletionObstruction"]:
    path=(packet/(name+".lean")).relative_to(evidence).as_posix()
    sources[name]=frozen(name,path)
if phase=="physical":
    cache=work/"statement.git"
    subprocess.run(["git","init","--bare","--quiet",str(cache)],check=True)
    statement="dbd51d6176978b2a6a89be618e5deb0843295f57"
    git(cache,"fetch","--quiet","--no-tags","https://github.com/lefttosolve2/open-math-agents.git",statement)
    sources["OMAStatements/S_erdos_132"]=git(cache,"cat-file","blob",statement)
names = {
  "SixColourWords": {"check11","check12","check13","check14","thirteen_counts"},
  "DeletionAverages": {"no_thirteen_one_rare_average","no_fourteen_one_rare_averages"},
  "DeletionMeanTransfer": {"sum_deleting_multiplicity","deletion_mean_witnesses"},
  "CanonicalDeletionObstruction": {"exclude_thirteen_projected_deletions","exclude_fourteen_projected_deletions"}
}
approved={"propext","Classical.choice","Quot.sound"}
records={}
for name in compiled[phase]:
    src=work/(name+".lean"); obj=work/(name+".olean")
    src.parent.mkdir(parents=True,exist_ok=True)
    src.write_bytes(sources[name])
    args=["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
    print("+",*args,flush=True)
    result=subprocess.run(args,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    output=result.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
    print(output,flush=True)
    print("EXIT",result.returncode,name,flush=True)
    (receipt/(name.replace("/",".")+".log")).write_bytes(result.stdout)
    assert result.returncode==0,(name,result.returncode)
    if name!="OMAStatements/S_erdos_132":
        assert "declaration uses 'sorry'" not in output and "sorryAx" not in output
    reports=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",output,re.M)
    for declaration,axes in reports:
        assert {a.strip() for a in axes.split(",") if a.strip()} <= approved,(declaration,axes)
    if name in names:
        assert {n for n,_ in reports} == {"Erdos132.SixColourFacets."+d for d in names[name]}
    rec={"source_sha256":digest(src.read_bytes()),"object_sha256":digest(obj.read_bytes()),
         "stdout_sha256":digest(result.stdout),"exit_status":result.returncode,"command":args,"axioms":dict(reports)}
    records[name]=rec
    (receipt/(phase+"-modules.json")).write_text(json.dumps(records,indent=2)+"\n",encoding="utf-8")
    if phase=="physical" and name!="OMAStatements/S_erdos_132":
        # A failed downstream module should still leave its exact, successfully checked dependencies.
        target=receipt/"checked-dependencies";target.mkdir(exist_ok=True)
        for artifact in src.parent.glob(src.stem+".*"):
            if artifact.is_file():
                shutil.copyfile(artifact,target/artifact.name)
    if name=="OMAStatements/S_erdos_132":
        target=receipt/"canonical-object";target.mkdir(exist_ok=True)
        for artifact in src.parent.glob("S_erdos_132.*"):
            shutil.copyfile(artifact,target/artifact.name)
        (target/"receipt.json").write_text(json.dumps({**rec,"source_blob":statement,
            "lean":version,"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474"},indent=2)+"\n",encoding="utf-8")
(receipt/(phase+"-result.json")).write_text(json.dumps({"compiler":version,"phase":phase,
    "git_commit":os.environ.get("GITHUB_SHA"),"checked_modules":list(records),"exit_status":0},indent=2)+"\n")
