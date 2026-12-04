"""Compile the symbolic bound, thirty residue classes, and their universal consequence."""

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time

from build_rough import generate


FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOCK = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
BASE = {"registered-statement.lean": "dd2b62d76275db92db5a5f150f6e3249b5ce27e7f0479886f5c84f03936a1c29",
        "ResidualCertificate.lean": "3d834478c2c1df2637681bcdf3a3d1757b1982b81a2d1366509bfff5d4407fbb",
        "BoundedCount.lean": "1f75b571d3feb5dea495064efde542f8448802416ae92b4e6c702b9a8151bb39"}
DATA = {"coefficients.json": "a2519130ad327f98b339cd679bf3a9faee9f67dc3b02e6c0e0b8884e9c57ef32",
        "indices.json": "9785b9153d364cadcae628b4f4641159b46b7d3b0a8bbcf3e957ba8f5124dda7"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def output(cmd, cwd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def check(base, formal, result, receipt):
    packet = Path(__file__).resolve().parent
    for directory, pinned in ((base, BASE), (packet, DATA)):
        for filename, expected in pinned.items():
            require(sha(directory/filename) == expected, f"input mismatch: {filename}")
    require(output(["git","rev-parse","HEAD"],formal) == FORMAL, "formal pin")
    require(sha(formal/"lake-manifest.json") == LOCK, "dependency lock")
    require(output(["git","rev-parse","HEAD"],formal/".lake/packages/mathlib") == MATHLIB,"Mathlib pin")
    lean = output(["elan","which","lean"],formal)
    version = output([lean,"--version"],formal)
    require("4.33.1" in version and COMPILER[:12] in version, "compiler pin")
    paths = output(["lake","env","printenv","LEAN_PATH"],formal).split(os.pathsep)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(result)] + [str((formal/p).resolve()) for p in paths if p])
    receipt.update(formal_commit=FORMAL, mathlib_commit=MATHLIB, toolchain=version,
                   input_sha256={**BASE, **DATA})
    canonical = result/"OMAStatements/S_oeis_a154404.lean"
    canonical.parent.mkdir(exist_ok=True)
    shutil.copyfile(base/"registered-statement.lean",canonical)
    for name in ("ResidualCertificate","BoundedCount"):
        shutil.copyfile(base/(name+".lean"),result/(name+".lean"))
    for name in ("RoughUnion","RoughFamily"):
        shutil.copyfile(packet/(name+".lean"),result/(name+".lean"))
    generated = generate(packet/"coefficients.json",packet/"indices.json",result)
    receipt["generated_sha256"] = generated
    receipt["helper_sha256"] = {f:sha(result/f) for f in ("RoughUnion.lean","RoughFamily.lean")}
    lock = threading.Lock()

    def compile_module(name, audit=False):
        cmd = [lean] + ([] if audit else ["-o",name+".olean"]) + [name+".lean"]
        stage = {"label":name,"command":cmd,"cwd":str(result),"status":"running",
                 "timeout_seconds":600,"exit_code":None}
        def log():
            with (result/"commands.log").open("a") as out:
                out.write(json.dumps(stage)+"\n")
            print(json.dumps(stage),flush=True)
        with lock:
            receipt["commands"].append(stage)
            log()
        started = time.monotonic()
        try:
            proc = subprocess.run(cmd,cwd=result,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
            raw=proc.stdout
            stage.update(status="passed" if proc.returncode==0 else "failed",exit_code=proc.returncode)
        except subprocess.TimeoutExpired as err:
            raw=err.stdout or b""
            stage["status"]="timed_out"
        stage.update(elapsed_seconds=round(time.monotonic()-started,3),log_bytes=len(raw),
                     log_sha256=hashlib.sha256(raw).hexdigest())
        (result/(Path(name).name+".log")).write_bytes(raw)
        with lock:
            print(raw.decode("utf-8","replace"),flush=True)
            log()
        require(stage["status"]=="passed",f"{name} {stage['status']}")

    for name in ("OMAStatements/S_oeis_a154404","ResidualCertificate","BoundedCount","RoughUnion","RoughFamily"):
        compile_module(name)
    classes = [f"RoughClass{i:02d}" for i in range(30)]
    # Test one full class before starting the other independent elaborations.
    compile_module(classes[0])
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        for _ in pool.map(compile_module,classes[1:]):
            pass
    compile_module("Rough73")
    names=["HouZengRough."+name for name in ("weighted_union_bound","weighted_survivor_count",
                                             "bucket_sound","family_sound","three_rough_residuals")]
    names.extend(f"HouZengRough.{cl}.bound" for cl in classes)
    (result/"Audit.lean").write_text("import Rough73\n"
        "example : ∀ n : ℕ, 49807516614308 ≤ n → HouZengRough.HasThree n := HouZengRough.three_rough_residuals\n" +
        "".join("#print axioms "+n+"\n" for n in names))
    compile_module("Audit",audit=True)
    raw=(result/"Audit.log").read_text()
    reports={}
    for n in names:
        m=re.findall("'"+re.escape(n)+r"' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",raw)
        require(len(m)==1,f"missing/ambiguous axiom report: {n}")
        vs=re.search(r"\[([^\]]*)\]",m[0])
        axioms=sorted(v.strip() for v in vs[1].split(",") if v.strip()) if vs else []
        require(set(axioms)<={"propext","Classical.choice","Quot.sound"},f"unexpected axiom {n}: {axioms}")
        reports[n]=axioms
    receipt.update(status="kernel_checked",axioms=reports,threshold="49807516614308",prime_limit=73,
                   number_of_distinct_shifts=3,scope="universal rough-residual lower bound")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base",type=Path,required=True)
    parser.add_argument("--formal",type=Path,required=True)
    parser.add_argument("--results",type=Path,required=True)
    a=parser.parse_args()
    results=a.results.resolve()
    results.mkdir(parents=True,exist_ok=True)
    receipt={"status":"failed","commands":[],"full_conjecture_proved":False,"submitted":False}
    try:
        check(a.base.resolve(),a.formal.resolve(),results,receipt)
    except (ValueError,OSError,subprocess.SubprocessError) as err:
        receipt["error"]=str(err)
    (results/"result.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({"status":receipt["status"],"error":receipt.get("error")}),flush=True)
    return int(receipt["status"]!="kernel_checked")


if __name__=="__main__":
    sys.exit(main())
