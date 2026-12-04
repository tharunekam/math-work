#!/usr/bin/env python3
"""Run one bounded full28 process and capture Linux child resource use."""
import json,resource,subprocess,sys,time
from pathlib import Path
if len(sys.argv)!=9:raise ValueError("mode count id sample soft hard tsv time_json")
mode,count,idx,sample,soft,hard,out,meas=sys.argv[1:]
if mode not in ("benchmark","shard") or not 0<int(soft)<int(hard)<=3600:raise ValueError("bad bounds")
cmd=["timeout","--signal=KILL",str(int(hard))+"s","./full28-probe","full28-residual-candidates.txt",mode,count,idx,sample,soft]
start=time.monotonic()
with Path(out).open("w") as f:r=subprocess.run(cmd,stdout=f,check=False)
t=resource.getrusage(resource.RUSAGE_CHILDREN)
Path(meas).write_text(json.dumps({"command":cmd,"returncode":r.returncode,"wall_seconds":time.monotonic()-start,"user_seconds":t.ru_utime,"system_seconds":t.ru_stime,"max_rss_kib_linux":t.ru_maxrss},indent=2,sort_keys=True)+"\n")
raise SystemExit(r.returncode if r.returncode>=0 else 128-r.returncode)
