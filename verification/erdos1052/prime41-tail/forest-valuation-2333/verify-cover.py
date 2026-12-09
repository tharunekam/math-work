"""Replay the source construction and the composed cutoff using pinned Lean 4.33.1."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
os.chdir(root)
env = os.environ.copy()
tool_bin = Path(env.get("LEAN_BIN", "/tmp/w47-sun-kernel/bin"))
env["PATH"] = f"{tool_bin}:{env['PATH']}"
paths = [str(root), str(root/"forest-recheck"), str(root.parent/"h2-split")]
if Path("/dev/shm/w50-4331-init/Init.olean").is_file():
    paths.append("/dev/shm/w50-4331-init")
    env["LD_LIBRARY_PATH"] = "/dev/shm/w50-4331-elf:" + env.get("LD_LIBRARY_PATH", "")
env["LEAN_PATH"] = os.pathsep.join(paths+[env.get("LEAN_PATH","")])
version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
modules = ["Repeated41UniqueSupplier", "Repeated41CoverCutoff"]
receipt_path = Path("cover-receipt.json")
if sys.argv[1:]: modules = sys.argv[1:]
receipt = json.loads(receipt_path.read_text()) if receipt_path.exists() else {"lean":version,"modules":{}}
for module in modules:
    src = Path(module+".lean")
    obj = Path(module+".olean")
    checks = []
    for cmd in (["lean","-j1","-M550","-DElab.async=false","-DwarningAsError=true","-o",str(obj),str(src)],
                ["leanchecker",module]):
        t = time.monotonic()
        with Path(module+"."+cmd[0]+".log").open("wb") as target:
            child = subprocess.Popen(cmd,stdout=target,stderr=subprocess.STDOUT,env=env)
            _, status, usage = os.wait4(child.pid,0)
            child.returncode = os.waitstatus_to_exitcode(status)
        output = Path(module+"."+cmd[0]+".log").read_text()
        checks.append(dict(argv=cmd,exit=child.returncode,output=output,
                           seconds=round(time.monotonic()-t,2),peak_rss_kib=usage.ru_maxrss))
        print(cmd[0], module, child.returncode, output,flush=True)
        if child.returncode:sys.exit(1)
    receipt["modules"][module] = {"source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),
        "olean_sha256":hashlib.sha256(obj.read_bytes()).hexdigest(),"checks":checks}
    receipt_path.write_text(json.dumps(receipt,indent=2)+"\n")
