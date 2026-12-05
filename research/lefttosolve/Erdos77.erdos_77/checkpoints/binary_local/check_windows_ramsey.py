"""Replay the pinned proof checkers on the native compiler and preserve its raw output."""
import argparse
import base64
import importlib.util
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
from hashlib import sha256

RESEARCH = "research/lefttosolve/Erdos77.erdos_77"
BASE = RESEARCH + "/checkpoints/binary_local"
PIVOT = {"BinaryFibers", "RamseyTripleEnergy", "BinaryGraphCaps", "BinaryBent", "BinaryTripleException"}
CHECKERS = {"ball": "check_row_ball.py", "modules": "check_module_replacement.py", "inverse": "check_inverse.py", "first-moment": "check_first_moment.py",
            "cell": "check_cell_grid.py", "width": "check_modular_arity.py", "twin-all": "check_twin_all.py"}
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PUBLISHED = "12a1781f83ae71745f9bf2ca67afb717125508e5"

def run(cmd, cwd, **kw):
    return subprocess.run(cmd, cwd=cwd, check=True, **kw)

def blob(repo, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", "HEAD:" + path])

def head(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

def digest(data):
    return sha256(data).hexdigest()

def require_hash(data, expected):
    if digest(data) != expected:
        raise ValueError("checksum mismatch: " + digest(data) + " != " + expected)
    return data

def main(args):
    root=Path.cwd().resolve()
    ev=root/"evidence"; formal=root/"formal"; old=root/"prerequisite"; pub=root/"published"
    out=root/"results"; stage=root/"stage"; out.mkdir(exist_ok=True); stage.mkdir(exist_ok=True)
    if head(ev)!=os.environ["GITHUB_SHA"] or head(old)!=args.prerequisite or head(formal)!=FORMAL:
        raise ValueError("repository head drift")
    if args.suite in ("ball","cell","first-moment","width") and head(pub)!=PUBLISHED:
        raise ValueError("published first-moment revision drift")
    manifest=require_hash(blob(formal,"lake-manifest.json"),"c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9")
    (out/"lake-manifest.json").write_bytes(manifest)
    pins={p["name"]:p["rev"] for p in json.loads(manifest)["packages"]}
    if pins["mathlib"]!=MATHLIB or any(head(formal/".lake"/"packages"/n)!=h for n,h in pins.items()):
        raise ValueError("package checkout drift")
    version=subprocess.check_output([os.environ["NATIVE_LEAN"],"--version"],text=True).strip()
    if LEAN not in version: raise ValueError(version)
    (out/"lean-version.txt").write_text(version+"\n",encoding="utf-8")
    (out/"package-pins.json").write_text(json.dumps(pins,indent=2)+"\n",encoding="utf-8")
    checker=ev/BASE/CHECKERS[args.suite]
    spec=importlib.util.spec_from_file_location("pinned_checker",checker)
    checkmod=importlib.util.module_from_spec(spec);spec.loader.exec_module(checkmod)
    sources={}
    for name in checkmod.MODULES:
        path=stage/Path(*name.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True,exist_ok=True)
        if name=="Support": data=require_hash(blob(old,RESEARCH+"/Support.lean"),"69eb6126db0a175f54b4f768bd8c413cd1119aaa4bff7de024d2cd0a5d53c1f6")
        elif name=="ClusterInterval": data=require_hash(blob(old,RESEARCH+"/checkpoints/ramsey_cluster/ClusterInterval.lean"),"72ce3c9663f7ebba27030b95b3357c6519766942bc1128e5e906ca10a234e2b3")
        elif name=="RamseyDrift": data=require_hash(blob(old,RESEARCH+"/checkpoints/ramsey_cluster/RamseyDrift.lean"),"e1f33c859be781a8618603d03e5b76aa55814419e1b9618b4f25d64135d0147b")
        elif name=="RamseyBounds": data=require_hash(blob(old,RESEARCH+"/RamseyBounds.Checkpoint3.lean"),"355fa2e3893b64436b071f82b222f5b50ab000afcf47703f6ed3fbc2894353f1")
        elif name in PIVOT:data=blob(old,BASE+"/"+name+".lean")
        elif name=="RamseyPivotThreshold":data=blob(ev,BASE+"/pivot-drafts/RamseyPivotThreshold.lean")
        elif name=="ErdosFirstMomentExternal":
            path.write_bytes(blob(pub,"ProbMethodCombinatorics/Ramsey.lean"))
            run([sys.executable,str(ev/BASE/"port_first_moment.py"),str(path),str(out/"external-lean4331-port.json")],root)
            data=path.read_bytes()
        elif name=="ErdosCellFirstMoment":
            data=require_hash(blob(ev,BASE+"/ErdosFirstMomentFinite.lean"),"3a7ee413fe8f37c76dccb3764710ee7681f5963c36ac146097c8cb1f3a3095d3")
            data=require_hash(data.replace(b"import RamseyBounds\n",b"import Support\n"),"1a468874b8d969b0652d2655f6063040420ad1376b22f5a3cf223bb1a9306496")
        elif name=="ProbMethodCombinatorics.Ramsey":data=b"import ErdosFirstMomentExternal\n"
        elif name.startswith("ProbMethodCombinatorics."):data=blob(pub,name.replace(".","/")+".lean")
        else:data=blob(ev,BASE+"/"+name+".lean")
        path.write_bytes(data);sources[name]=digest(data)
    (out/"source-sha256.json").write_text(json.dumps(sources,indent=2)+"\n",encoding="utf-8")
    lake_path=subprocess.check_output(["lake","env",sys.executable,"-c","import os;print(os.environ['LEAN_PATH'])"],cwd=formal,text=True).strip()
    cmd=[sys.executable,str(checker),"--lean",os.environ["NATIVE_LEAN"],"--commit",head(ev),"--source",str(stage),"--output",str(out),"--core-overlay",lake_path]
    release_hash = os.environ.get("NATIVE_RELEASE_SHA256", "f63029c0e1e6daed0f4807481b6fcd8f8b77fbce6d63f205c7f9191072387a7a")
    expected = {"Windows": {"f63029c0e1e6daed0f4807481b6fcd8f8b77fbce6d63f205c7f9191072387a7a"},
                "Darwin": {"88c45aad985b5d2a8d925fe10bd1296bd35f66f408480ab182d3facccd065a9d",
                           "93c475c1600360df35471bf6ed1c7fe118d7fb42be6915ead67724f7ad58dfaf"}}
    if release_hash not in expected.get(platform.system(), set()): raise ValueError("unexpected native compiler release for platform")
    (out/"invocation.json").write_text(json.dumps({"command":cmd,"suite":args.suite,"workspace_commit":head(ev),
        "prerequisite_commit":head(old),"formal_conjectures_commit":FORMAL,"mathlib_commit":MATHLIB,
        "release_archive":release_hash, "platform":platform.system(), "machine":platform.machine()},indent=2)+"\n",encoding="utf-8")
    status=subprocess.run(cmd,cwd=formal).returncode
    if (out/"olean").is_dir():shutil.rmtree(out/"olean")
    if (out/"receipt.json").is_file():
        receipt=json.loads((out/"receipt.json").read_text(encoding="utf-8"))
        for name,r in receipt["modules"].items():
            if not r["accepted"]:
                print("W16_DIAGNOSTIC",name,json.dumps(r.get("diagnostics",r.get("blocked",[])),ensure_ascii=True),flush=True)
        keep=["receipt.json","lean-version.txt","source-sha256.json","invocation.json","package-pins.json","lake-manifest.json"]
        keep += sorted(p.relative_to(out).as_posix() for p in (out/"logs").glob("*.log"))
        if (out/"external-lean4331-port.json").exists(): keep.append("external-lean4331-port.json")
        raw=out/"raw-proof.zip"
        with ZipFile(raw,"w",compression=ZIP_DEFLATED,compresslevel=9) as bundle:
            for name in keep:
                info=ZipInfo(name,date_time=(1980,1,1,0,0,0));info.compress_type=ZIP_DEFLATED
                bundle.writestr(info,(out/name).read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
        contents=raw.read_bytes();encoded=base64.b64encode(contents).decode("ascii")
        modules=receipt["modules"]
        audits=sum(len(v.get("axioms",{})) for v in modules.values() if v.get("accepted"))
        print("W16_NATIVE_RAW",args.suite,head(ev),digest(contents),len(contents),len(modules),audits,status,flush=True)
        for start in range(0,len(encoded),6000):
            print("W16_NATIVE_CHUNK",args.suite,start,encoded[start:start+6000],flush=True)
    raise SystemExit(status)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("suite",choices=CHECKERS);p.add_argument("prerequisite");main(p.parse_args())
