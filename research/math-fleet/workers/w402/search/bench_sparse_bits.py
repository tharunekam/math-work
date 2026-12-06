"""Time two kernel proofs on the same original graph masks and audit their declarations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit


def check(worker, output, lean_bin):
    output.mkdir(parents=True, exist_ok=True)
    manifest=json.loads((worker / "checker/sparse-bits.json").read_bytes())
    env=dict(os.environ)
    env["LEAN_PATH"]=str(output)
    env["PATH"]=str(lean_bin)+os.pathsep+env["PATH"]
    lean=lean_bin / ("lean.exe" if os.name=="nt" else "lean")
    version=subprocess.check_output([lean,"--version"],env=env).decode()
    if "4.33.1," not in version or manifest["compiler_source"] not in version:
        raise ValueError("unexpected native compiler")
    context={"lean":version,"worker":subprocess.check_output(["git","rev-parse","HEAD"],cwd=worker).decode().strip()}
    write_json(output / "context.json",context)
    print("W402_SPARSE_CONTEXT " + json.dumps(context,sort_keys=True),flush=True)
    results={}
    for item in manifest["modules"]:
        module=item["module"]
        raw=(worker / "sparse-bits" / (module+".lean")).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=item["sha256"]:
            raise ValueError("unexpected input bytes: "+module)
        (output / (module+".lean")).write_bytes(raw)
        log=output / (module+".log")
        code=run_command([lean,"-j1","-o",module+".olean",module+".lean"],output,log,300,env)
        result={**item,"exit":code,"accepted":False,"command":json.loads(log.with_suffix(".command.json").read_bytes())}
        if code==0:
            try:
                text=log.read_bytes().decode("utf-8",errors="replace")
                if re.search(r"(?im)^.*?warning:",text):
                    raise ValueError("kernel emitted a warning")
                result["axioms"]={name:axiom_audit(text,name) for name in item["declarations"]}
                result["olean_sha256"]=hashlib.sha256((output/(module+".olean")).read_bytes()).hexdigest()
                result["accepted"]=True
            except ValueError as error:
                result["audit_error"]=str(error)
        results[module]=result
        write_json(output / (module+".receipt.json"),result)
        print("W402_SPARSE_RESULT "+json.dumps(result,sort_keys=True),flush=True)
    return 0 if all(r["accepted"] for r in results.values()) else 1


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("worker","output","lean_bin"):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    raise SystemExit(check(args.worker.resolve(),args.output.resolve(),args.lean_bin.resolve()))
