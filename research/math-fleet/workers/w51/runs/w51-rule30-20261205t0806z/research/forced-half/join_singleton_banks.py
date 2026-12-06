"""Join separately checked sibling Lean modules from this exact Actions run."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

CODE =  "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
ALLOWED = {"propext","Classical.choice","Quot.sound"}

def obj(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def clean_record(v):
    assert v["passed"] and v["exit"] == 0 and not v["diagnostics"]
    assert set(v["axioms"]) == set(v["exports"])
    assert all(set(xs) <= ALLOWED for xs in v["axioms"].values())
    assert re.fullmatch(r"[a-f0-9]{64}",v["olean_sha256"])

def scope(path, commit, run, version):
    r=json.loads(path.read_bytes())
    assert r["passed"] and r["source_commit"]==commit and str(r["run"])==run
    assert r["lean"]==version and r["release_sha256"]==RELEASE
    for name, v in r["files"].items():
        clean_record(v)
        assert v["command"]==["lean","-j1","--json","-o",name+".olean",name+".lean"]
    return r["files"]

def main():
    root,downloads,out=map(Path,sys.argv[1:])
    root,downloads,out=root.resolve(),downloads.resolve(),out.resolve()
    code=root/"candidate/seven-history/singleton-atlas"
    inventory=json.loads((root/"research/forced-half/singleton-originals.json").read_text())
    commit=os.environ["GITHUB_SHA"]
    run=os.environ["GITHUB_RUN_ID"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==commit
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    assert "4.33.1" in version and CODE in version and "x86_64-unknown-linux-gnu" in version
    dependencies=scope(out/"receipt.json",commit,run,version)
    assert "W51ForcedSingletonLedger" in dependencies
    base=out/"compiled"
    for name,v in dependencies.items():
        assert sha256((base/(name+".olean")).read_bytes()).hexdigest()==v["olean_sha256"]
    records={}
    for ix,bank in enumerate(inventory["banks"]):
        name=bank["name"]
        folder=downloads/("w51-singleton-"+commit+"-"+name)
        audited=scope(folder/"receipt.json",commit,run,version)
        assert set(audited)==set(dependencies)|{name}
        for module,entry in dependencies.items():
            assert audited[module]["source_sha256"]==entry["source_sha256"]
            assert audited[module]["olean_sha256"]==entry["olean_sha256"]
        source=(code/(name+".lean")).read_bytes()
        assert obj(source)==bank["git_blob"]
        assert (folder/(name+".source.lean")).read_bytes()==source
        v=audited[name]
        assert sha256(source).hexdigest()==v["source_sha256"] and v["exports"]==bank["exports"]
        artifact=folder/"compiled"/(name+".olean")
        assert sha256(artifact.read_bytes()).hexdigest()==v["olean_sha256"]
        assert not (folder/(name+".stderr")).read_bytes()
        assert len((folder/(name+".stdout")).read_bytes())>0
        shutil.copyfile(artifact,base/artifact.name)
        records[name]={"exports":v["exports"],"source_sha256":v["source_sha256"],"olean_sha256":v["olean_sha256"]}
    assert len(records)==9 and sum(len(r["exports"]) for r in records.values())==154
    name="W51SingletonPhysical"
    raw=(code/(name+".lean")).read_bytes()
    assert obj(raw)==inventory["final_blob"]
    imports=re.findall(rb"^import (\w+)$",raw,re.M)
    assert set(x.decode() for x in imports)==set(records) and len(imports)==9
    assert not re.search(rb"\b(?:sorry|admit|axiom|sorryAx|native_decide)\b",raw)
    theorem="W51.SingletonPhysical.checked_singletons"
    padded=raw+b"\n"
    (out/(name+".source.lean")).write_bytes(raw)
    (base/(name+".lean")).write_bytes(padded+("#print axioms _root_."+theorem+"\n").encode())
    start_line=padded.count(b"\n")+1
    cmd=["lean","-j1","--json","-o",name+".olean",name+".lean"]
    proc=subprocess.run(cmd,cwd=base,env={**os.environ,"LEAN_PATH":str(base)},capture_output=True)
    (out/(name+".stdout")).write_bytes(proc.stdout)
    (out/(name+".stderr")).write_bytes(proc.stderr)
    msgs=[json.loads(line) for line in proc.stdout.splitlines()]
    diagnostics=[m for m in msgs if m.get("severity") in {"warning","error"}]
    for d in diagnostics:
        print(d,flush=True)
    assert proc.returncode==0 and not proc.stderr and not diagnostics
    reports=[m["data"] for m in msgs if m.get("severity")=="information" and m.get("pos")=={"line":start_line,"column":0}]
    assert len(reports)==1
    if reports[0]==f"'{theorem}' does not depend on any axioms":
        axioms=[]
    else:
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",reports[0],re.DOTALL)
        assert match and match[1]==theorem
        axioms=[s.strip() for s in match[2].split(",") if s.strip()]
    assert set(axioms)<=ALLOWED
    binary=(base/(name+".olean")).read_bytes()
    assert binary
    final={"source_commit":commit,"run":run,"lean":version,"release_sha256":RELEASE,
        "input_banks":records,"theorem":theorem,"source_sha256":sha256(raw).hexdigest(),
        "command":cmd,"exit":proc.returncode,"axioms":axioms,"olean_sha256":sha256(binary).hexdigest(),
        "stdout_sha256":sha256(proc.stdout).hexdigest(),"diagnostics":diagnostics,"root_proved":False,"passed":True}
    (out/"singleton-physical.json").write_text(json.dumps(final,indent=2)+"\n")
    print(json.dumps(final,sort_keys=True))
if __name__=="__main__":
    main()
