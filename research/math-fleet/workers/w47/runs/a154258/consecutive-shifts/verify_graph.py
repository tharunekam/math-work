"""Rebuild the Fibonacci graph, run the pinned Lean kernel, and emit exact receipts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from generate_graph import generate


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--jobs", default=2, type=int)
    cli.add_argument("--source-commit", required=True)
    args = cli.parse_args()
    root, out = args.source.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    generate(out)
    base = root / "hard-rectangle-proth"
    for src in [base/"lean/RectangleArithmetic.lean", base/"height-quartets/QuartetCore.lean",
                *(root/"consecutive-shifts"/(m+".lean") for m in ("ShiftCarry","ShiftDigits","ShiftMachine","ShiftMarkers","ExplicitWindows"))]:
        shutil.copyfile(src, out / src.name)
    cmd = [args.lean, "-j1", "--root=.", "-DautoImplicit=false"]
    env = {**os.environ, "LEAN_PATH":str(out), "MALLOC_ARENA_MAX":"1"}
    version = subprocess.check_output([args.lean, "--version"], text=True, env=env).strip()
    if "4.33.1" not in version or "819816b2e0a3" not in version:
        raise RuntimeError("Unexpected toolchain: " + version)
    print(version, flush=True)
    def check(module):
        src, obj, log = out/(module+".lean"), out/(module+".olean"), out/(module+".log")
        command = [*cmd, "-o", obj.name, src.name]
        with log.open("wb") as stream:
            status = subprocess.run(command, env=env, cwd=out, stdout=stream, stderr=subprocess.STDOUT)
        output = log.read_text()
        if status.returncode or not obj.is_file() or not obj.stat().st_size:
            raise RuntimeError(f"{module} failed, exit {status.returncode}\n{output}")
        if any(term in output for term in ("warning:","error:","sorryAx","Lean.ofReduceBool")):
            raise RuntimeError(module + " failed the declaration audit\n" + output)
        print(f"checked {module}\n{output}", end="" if output else "\n", flush=True)
        return {"module":module,"source_sha256":digest(src),"olean_sha256":digest(obj),
                "command":command,"exit":status.returncode,"stdout":output}

    records = [check(m) for m in ("RectangleArithmetic","QuartetCore","ShiftCarry","ShiftDigits","ShiftMachine","ShiftMarkers","ExplicitWindows")]
    order = (out/"order.txt").read_text().splitlines()
    with ThreadPoolExecutor(max_workers=max(1,args.jobs)) as pool:
        records.extend(pool.map(check,[m for m in order if m.startswith("ShiftData")]))
        records.append(check("ShiftTable"))
        records.extend(pool.map(check,[m for m in order if m.startswith("ShiftCert")]))
    records.extend(check(m) for m in order if m.startswith("ShiftCombine"))
    records.append(check("ShiftAllWords"))
    assert records[-1]["stdout"].count("depends on axioms:") == 1
    receipt={"source_commit":args.source_commit,"version":version,"modules":records,
             "states":9626,"transitions":19252,"exit":0}
    (out/"kernel-graph-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("checker_exit=0",flush=True)


if __name__ == "__main__":
    main()
