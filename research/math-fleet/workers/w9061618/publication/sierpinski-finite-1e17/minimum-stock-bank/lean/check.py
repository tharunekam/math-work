"""Check the 649 disjoint inputs with the release kernel and retain every native receipt."""
from pathlib import Path
import concurrent.futures
import hashlib
import json
import os
import shutil
import subprocess
import sys

lean, source, stage = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve()
stage.mkdir(parents=True, exist_ok=True)
for file in source.glob("*.lean"):
    shutil.copy2(file, stage/file.name)
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
version = subprocess.run([str(lean),"--version"],capture_output=True,check=True).stdout.decode()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
(stage/"version.txt").write_text(version)
(stage/"source-commit.txt").write_text(os.environ["GITHUB_SHA"]+"\n")
def check(name):
    file = stage/(name+".lean")
    cmd=[str(lean),"-j1","-DElab.async=false","-DwarningAsError=true","--json","-o",name+".olean",file.name]
    env=dict(os.environ,LEAN_PATH=str(stage))
    (stage/(name+".command.json")).write_text(json.dumps(cmd)+"\n")
    result=subprocess.run(cmd,cwd=stage,env=env,capture_output=True)
    for ext,data in ((".stdout",result.stdout),(".stderr",result.stderr)):
        (stage/(name+ext)).write_bytes(data)
    (stage/(name+".exit")).write_text(str(result.returncode)+"\n")
    print(name, result.returncode,flush=True)
    if result.returncode:
        print(result.stdout.decode(errors="replace"),result.stderr.decode(errors="replace"),flush=True)
        result.check_returncode()
    names={"SierpinskiMinimumData":["range_sound","lower_of_ranges"],"SierpinskiMinimumLower":["all_ranges","stock_cover_lower"]}
    wanted=names[name] if name in names else ["checkedGroup"+name.removeprefix("SierpinskiMinimumGroup")]
    audits=[json.loads(line)["data"] for line in result.stdout.splitlines() if line.strip()]
    for th in wanted:
        match=[m for m in audits if m.startswith("'SierpinskiMinimum."+th+"' ")]
        assert len(match)==1, (name,th,audits)
        allowed=match[0].endswith("does not depend on any axioms") or (
            "depends on axioms: [" in match[0] and set(match[0].split("[",1)[1].rstrip("]").split(", "))<={"propext","Classical.choice","Quot.sound"})
        assert allowed, match
    meta={"input_sha256":digest(file),"olean_sha256":digest(stage/(name+".olean")),"audits":audits}
    (stage/(name+".receipt.json")).write_text(json.dumps(meta,indent=2)+"\n")
check("SierpinskiMinimumData")
groups=sorted(f.stem for f in stage.glob("SierpinskiMinimumGroup*.lean"))
assert len(groups)==14
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    list(pool.map(check,groups))
check("SierpinskiMinimumLower")
