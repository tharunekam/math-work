"""Build the sponsor dependency and audit each new declaration with the native stock kernel."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(os.environ["GITHUB_WORKSPACE"])
source = root/"source"
kit = root/"sponsor"
study = Path(__file__).resolve().parent
spec = json.loads((study/"source-pins.json").read_bytes())
out = root/"receipt"
out.mkdir(exist_ok=True)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def git(repo, *args):
    return subprocess.check_output(["git",*args],cwd=repo)
assert git(source,"rev-parse","HEAD").decode().strip()==os.environ["GITHUB_SHA"]
assert git(kit,"rev-parse","HEAD").decode().strip()==spec["sponsor"]["commit"]
for entry in spec["sponsor"]["sources"]:
    raw = (kit/entry["path"]).read_bytes()
    assert sha(raw)==entry["sha256"] and blob(raw)==entry["git"]
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.35.0" in version and "aarch64" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
command = ["lake","build","Ruliology.CellularAutomata.Rule30ZeroWallDiagonals","Ruliology.CellularAutomata.Rule30PeriodThreeWestCut"]
package = subprocess.run(command,cwd=kit/"lean",capture_output=True)
(out/"sponsor.stdout").write_bytes(package.stdout)
(out/"sponsor.stderr").write_bytes(package.stderr)
result = {"run":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
          "head":os.environ["GITHUB_SHA"],"proof_source":os.environ["PROOF_SOURCE"],
          "version":version,"archive":spec["sponsor"]["linux_arm64_archive"],
          "sponsor":spec["sponsor"]["commit"],"build":{"argv":command,"exit":package.returncode,
          "stdout_sha256":sha(package.stdout),"stderr_sha256":sha(package.stderr)},"modules":{}}
def save():
    (out/"receipt.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
save()
print("W51_SPONSOR_BUILD",package.returncode,version,flush=True)
if package.returncode:
    print(package.stdout.decode(errors="replace")[-8000:],package.stderr.decode(errors="replace")[-8000:])
    raise SystemExit(package.returncode)
libraries=kit/"lean"/".lake"/"build"/"lib"/"lean"
dependency=libraries/"Ruliology"/"CellularAutomata"/"Rule30ZeroWallDiagonals.olean"
assert dependency.is_file() and dependency.stat().st_size>0
result["build"]["target_olean_bytes"]=dependency.stat().st_size
result["build"]["target_olean_sha256"]=sha(dependency.read_bytes())
allowed={"propext","Classical.choice","Quot.sound"}
for name in ("W51CodedWallComplexity","W51PhysicalThreeGate"):
    unit=spec["modules"][name]
    raw=git(source,"cat-file","blob","HEAD:"+unit["path"])
    assert sha(raw)==unit["sha256"] and blob(raw)==unit["git"]
    assert not re.search(rb"\b(?:admit|sorry|sorryAx|native_decide)\b|^\s*axiom\s",raw,re.M)
    names=unit["exports"]
    (out/(name+".source.lean")).write_bytes(raw)
    audited=raw+b"\n"+b"".join(("#print axioms _root_."+n+"\n").encode() for n in names)
    first=(raw+b"\n").count(b"\n")+1
    (out/(name+".lean")).write_bytes(audited)
    obj=out/(name+".olean")
    assert not obj.exists()
    argv=["lean","-j1","--json","-o",obj.name,name+".lean"]
    check=subprocess.run(argv,cwd=out,env={**os.environ,"LEAN_PATH":os.pathsep.join([str(out),str(libraries)])},capture_output=True)
    (out/(name+".stdout")).write_bytes(check.stdout)
    (out/(name+".stderr")).write_bytes(check.stderr)
    issues, reports=[],{}
    for line in check.stdout.splitlines():
        msg=json.loads(line)
        if msg.get("severity") in ("warning","error"):
            issues.append(msg)
        pos=msg.get("pos",{})
        k=pos.get("line",0)-first
        if msg.get("severity")!="information" or pos.get("column")!=0 or not 0<=k<len(names):
            continue
        n=names[k]
        data=msg.get("data","")
        if data=="'"+n+"' does not depend on any axioms":
            deps=[]
        else:
            value=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data,re.S)
            assert value and value[1]==n,(n,data)
            deps=[v.strip() for v in value[2].split(",") if v.strip()]
        assert n not in reports
        reports[n]=deps
    ok=(check.returncode==0 and not check.stderr and not issues and set(reports)==set(names)
        and all(set(ds)<=allowed for ds in reports.values()) and obj.is_file() and obj.stat().st_size>0)
    result["modules"][name]={"argv":argv,"cwd":str(out),"source_git":blob(raw),"source_sha256":sha(raw),
        "exit":check.returncode,"passed":ok,"diagnostics":issues,"axioms":reports,
        "stdout_sha256":sha(check.stdout),"stderr_sha256":sha(check.stderr),
        "olean_bytes":obj.stat().st_size if obj.is_file() else 0,
        "olean_sha256":sha(obj.read_bytes()) if obj.is_file() else None}
    save()
    print("W51_CODED_COMPLEXITY",name,check.returncode,ok,json.dumps(reports),flush=True)
    for issue in issues:
        print(name,json.dumps(issue,ensure_ascii=False),flush=True)
    if not ok:
        raise SystemExit(1)
