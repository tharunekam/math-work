"""Join original proof archives after checking run, compiler, source and object identities."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

here = Path(__file__).resolve().parent
build, compiler, audit = (Path(x).resolve() for x in sys.argv[1:4])
inputs=json.loads((here/"verified-parents.json").read_text())
build.mkdir(parents=True,exist_ok=True)
audit.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output([str(compiler),"--version"],text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
standard={"propext","Classical.choice","Quot.sound"}
repo=os.environ["GITHUB_REPOSITORY"]

def api(path):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{repo}/{path}"]))

def digest(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        while chunk:=f.read(1<<20):h.update(chunk)
    return h.hexdigest()

def restore(label, expected_name):
    item=inputs[label]
    run=api(f"actions/runs/{item['run']}")
    assert run["head_sha"]==item["commit"]
    asset=api(f"actions/artifacts/{item['artifact']}")
    assert not asset["expired"] and asset["name"]==expected_name+"-"+item["commit"]
    assert asset["workflow_run"]["id"]==item["run"] and asset["workflow_run"]["head_sha"]==item["commit"]
    assert asset["digest"]=="sha256:"+item["archive_sha256"]
    with TemporaryDirectory(dir=audit) as tmp:
        archive=Path(tmp)/"input.zip"
        with archive.open("wb") as sink:
            subprocess.run(["gh","api",f"repos/{repo}/actions/artifacts/{asset['id']}/zip"],stdout=sink,check=True)
        assert digest(archive)==item["archive_sha256"] and archive.stat().st_size==asset["size_in_bytes"]
        with ZipFile(archive) as z:
            assert z.testzip() is None
            entries=[(Path(n).name,n) for n in z.namelist() if not n.endswith("/")]
            by_name=dict(entries)
            assert len(by_name)==len(entries)
            if label=="opposites":
                meta=json.loads(z.read(by_name["index.json"]))
                assert meta["version"]==version and meta["worker"]==item["commit"] and int(meta["run"])==item["run"]
                expected={"Sparse33Logic","SixOppositeBase","AllSixOpposites"}|{f"OppositeHalf{i:02}" for i in range(25)}
                info=meta["modules"]
            else:
                meta=json.loads(z.read(by_name["bridge-receipt.json"]))
                assert meta["compiler"]==version and meta["source"]==item["commit"] and int(meta["run"])==item["run"]
                assert meta["exit_status"]==0 and all(set(xs)<=standard for xs in meta["axioms"].values())
                info=meta["modules"]
                assert {"SixSourceSemantics","SixSourceTable","SevenSourceWords","CentralFibre"}<=set(info)
                expected=set(info)
            assert set(info)==expected
            for module,data in info.items():
                assert data["exit_status"]==0 and all(set(xs)<=standard for xs in data.get("axioms",{}).values())
                name=module+".olean"
                claimed=data["olean_sha256"] if label=="opposites" else data["object_sha256"]
                dest=build/name
                with z.open(by_name[name]) as f:
                    tmpobj=Path(tmp)/name
                    with tmpobj.open("wb") as to:shutil.copyfileobj(f,to)
                assert digest(tmpobj)==claimed
                if dest.exists():
                    assert digest(dest)==claimed, "Original object mismatch: "+name
                else:
                    shutil.move(tmpobj,dest)
            (audit/(label+"-receipt.json")).write_text(json.dumps(meta,indent=2)+"\n")

restore("semantics","six-source-bridge")
restore("opposites","unrestricted-958")
source_run=inputs["catalogue_complement"]
assert source_run["run"]==47831860578 and source_run["commit"]=="6171ff0fe5fad18becafad55c9ba33c8f6805833"
assert api("actions/runs/"+str(source_run["run"]))["head_sha"]==source_run["commit"]
resolution=here.parents[1]/"resolution"
subprocess.run([sys.executable,str(resolution/"join-originals.py"),str(build),str(compiler),str(audit/"sources"),
                "--restore-run",str(source_run["run"]),"--archives-only"],check=True)
source=here/"AllSixSourcesJoined.lean"
shutil.copyfile(source,build/source.name)
assert not re.search(r"\b(sorry|admit|native_decide|sorryAx|implemented_by)\b|^\s*(?:unsafe|axiom)\s",source.read_text(),re.M)
command=[str(compiler),"-j1","-s","262144","-DwarningAsError=true","-o","AllSixSourcesJoined.olean",source.name]
with (audit/"stdout.log").open("wb") as log:
    subprocess.run(command,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),stdout=log,stderr=subprocess.STDOUT,check=True)
output=(audit/"stdout.log").read_text()
print(output,flush=True)
assert not re.search(r"(?m)\b(error|warning):|sorryAx",output)
declarations={"Erdos142Interval90.SixSiteBridge."+x for x in ["excluded","front_cap","both_front_caps"]}
used={}
for name,lst in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",output):
    terms=[x.strip() for x in lst.split(",") if x.strip()]
    assert name not in used and not set(terms)-standard
    used[name]=terms
assert set(used)==declarations
result={"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
        "parents":inputs,"command":command,"exit_status":0,"source_sha256":digest(source),
        "object_sha256":digest(build/"AllSixSourcesJoined.olean"),"stdout_sha256":digest(audit/"stdout.log"),
        "axioms":used,"catalogues":78,"physical_words":958,"legal_prefixes":{"6":78,"7":224,"8":32}}
(audit/"joint.json").write_text(json.dumps(result,indent=2)+"\n")
