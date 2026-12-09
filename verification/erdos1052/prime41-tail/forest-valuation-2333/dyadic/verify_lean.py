"""Compile and recheck all arithmetic modules in stock Lean 4.33.1."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
os.chdir(root)
default_bin = "/workspace/scratch/619c7e5ce9e8/e1052-20261208/kernel-complete/lean-4.33.1-linux/bin"
bin_path = Path(os.environ.get("LEAN_BIN", default_bin))
env = os.environ.copy()
env["PATH"] = str(bin_path) + os.pathsep + env["PATH"]
env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(root), env.get("LEAN_PATH")]))
if Path("/dev/shm/w50-4331-init/Init.olean").is_file() and bin_path == Path(default_bin):
    env["LEAN_PATH"] += os.pathsep + "/dev/shm/w50-4331-init"
    env["LD_LIBRARY_PATH"] = os.pathsep.join(filter(None, ["/dev/shm/w50-4331-elf", env.get("LD_LIBRARY_PATH")]))
lean, checker = str(bin_path / "lean"), str(bin_path / "leanchecker")
modules = ["Repeated41DyadicData", *[f"Repeated41DyadicBlocks{i:02}" for i in range(11)], "Repeated41DyadicCutoff"]
receipt = {"lean_version": subprocess.check_output([lean, "--version"], env=env, text=True).strip(),
           "modules": modules, "builds": [], "checks": []}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(command, log):
    t = time.monotonic()
    with log.open("wb") as f:
        p = subprocess.Popen(command, env=env, stdout=f, stderr=subprocess.STDOUT)
        _,status,usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    return {"argv": [Path(command[0]).name, *command[1:]], "exit": p.returncode,
            "seconds": round(time.monotonic()-t,3), "peak_rss_kib": usage.ru_maxrss,
            "output": log.read_text()}
def flush():
    Path("receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
for name in modules:
    source, obj = Path(name+".lean"), Path(name+".olean")
    result = run([lean,"-j1","-M550","-DElab.async=false","-DwarningAsError=true","-o",obj.name,source.name],root/(name+".log"))
    result.update(source_sha256=digest(source))
    if result["exit"] == 0:
        result["olean_sha256"] = digest(obj)
    receipt["builds"].append(result); flush()
    print(name,result["exit"],result["seconds"],result["peak_rss_kib"],result["output"],flush=True)
    if result["exit"] != 0: sys.exit(1)
for item in [modules[-1]]:
    result = run([checker, "--fresh", item],root/"kernel.log")
    receipt["checks"].append(result); flush()
    print("kernel",result,flush=True)
    if result["exit"] != 0: sys.exit(1)
