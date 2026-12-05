"""Elaborate a complete finite representation proof in an empty directory with pinned Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit",type=int)
    parser.add_argument("source_dir",type=Path)
    parser.add_argument("source_commit")
    parser.add_argument("--lean",required=True)
    parser.add_argument("--receipt",type=Path,required=True)
    parser.add_argument("--period-source",type=Path)
    args=parser.parse_args()
    assert args.limit in (65535,1000000)
    assert re.fullmatch("[0-9a-f]{40}",args.source_commit)
    compiler=shutil.which(args.lean)
    if compiler is None:
        raise FileNotFoundError(args.lean)
    version=subprocess.check_output([compiler,"--version"],text=True).strip()
    assert "4.33.1" in version and "819816b2" in version
    modules=["PeriodicMask","ShiftBits","BitSieveData","BitFactors","CorePrefix",
             f"BitData{args.limit}",f"Core{args.limit}"]
    if (args.source_dir/f"BitWords{args.limit}.lean").exists():
        modules.insert(-2,f"BitWords{args.limit}")
    report={"source_commit":args.source_commit,"source_path":"research/math-fleet/workers/w47/runs/a154258/bit-prefix",
            "lean_version":version,"exact_integer_interval":[5,args.limit],"modules":[]}
    with tempfile.TemporaryDirectory() as raw:
        root=Path(raw)
        env=dict(os.environ)
        env["LEAN_PATH"]=str(root)+os.pathsep+env.get("LEAN_PATH","")
        for name in modules:
            orig=args.source_dir/(name+".lean")
            if name=="PeriodicMask" and args.period_source:
                orig=args.period_source
            content=orig.read_bytes()
            assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',content)
            src=root/(name+".lean")
            src.write_bytes(content)
            command=[compiler,"-j1","-DautoImplicit=false","-o",name+".olean",name+".lean"]
            start=time.monotonic()
            run=subprocess.run(command,cwd=root,capture_output=True,text=True,env=env)
            assert run.returncode==0,(name,run.stderr,run.stdout)
            output=run.stdout+run.stderr
            assert all(w not in output for w in ("warning:","error:", "sorryAx","Lean.ofReduceBool"))
            for declared in re.findall(r"depends on axioms: \[([^\]]*)\]",output):
                assert set(declared.split(", "))<={"propext","Classical.choice","Quot.sound"}
            report["modules"].append({"source_path":name+".lean",
              "git_blob":hashlib.sha1(f"blob {len(content)}\0".encode()+content).hexdigest(),
              "sha256":hashlib.sha256(content).hexdigest(),"command":command,
              "stdout":run.stdout,"stderr":run.stderr,"exit":run.returncode,
              "seconds":round(time.monotonic()-start,3)})
    assert f"Cert{args.limit}.core_prefix" in report["modules"][-1]["stdout"]
    report["verification_scope"]="Exact finite representation using the elementary natural-number definitions of prime, oddness and Fibonacci recurrence. Separate Mathlib signature transfer is checked on its own."
    args.receipt.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(dict(upper=args.limit,modules=len(modules),exit=0,lean=version)))


if __name__=="__main__":
    main()
