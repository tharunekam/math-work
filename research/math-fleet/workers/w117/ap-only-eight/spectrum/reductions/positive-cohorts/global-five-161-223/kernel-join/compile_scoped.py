"""Compile named kernel modules, failing on axioms manufactured by unevaluated or native proof shortcuts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from datetime import datetime, timezone
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for name in sys.argv[1:]:
    src=Path(name+".lean");obj=Path(name+".olean");log=Path(name+".log")
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:raise ValueError(version)
    memory_kib = int(next(l.split()[1] for l in Path("/proc/meminfo").read_text().splitlines() if l.startswith("MemTotal:")))
    available_mib = memory_kib // 1024
    cg = Path("/sys/fs/cgroup/memory.max")
    if cg.is_file() and cg.read_text().strip().isdigit():
        available_mib = min(available_mib, int(cg.read_text()) // 1048576)
    final_mib = max(5200, min(13400, available_mib - 1800))
    cmd=["lean","-Dexponentiation.threshold=1024","-j","1","-M",str(final_mib),"-s","32768","-o",str(obj),str(src)]
    env=os.environ.copy();env["LEAN_PATH"]=str(Path.cwd())+os.pathsep+env.get("LEAN_PATH","")
    print("Scoped ordinary Lean memory allowance", name, final_mib, "MiB", flush=True)
    start=datetime.now(timezone.utc).isoformat();clock=time.monotonic()
    with log.open("wb") as f:
        rc=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env).returncode
    text=log.read_text();print(text,flush=True)
    r={"source_head":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),"name":name,
       "command":cmd,"lean":version,"started":start,"elapsed_seconds":round(time.monotonic()-clock,3),"exit":rc,
       "source_sha256":sha(src),"object_sha256":sha(obj) if obj.exists() else None,"stdout":text}
    Path(name+".json").write_text(json.dumps(r,indent=2)+"\n")
    print(name,r["source_sha256"],r["object_sha256"],r["elapsed_seconds"],flush=True)
    if rc or not obj.is_file() or any(s in text for s in ("warning:","error:","sorryAx","Lean.ofReduceBool")):
        raise SystemExit(1)
