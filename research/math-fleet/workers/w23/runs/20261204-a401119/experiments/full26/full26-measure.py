#!/usr/bin/env python3
"""Launch exactly one bounded census command and measure child process resource usage."""
import json, os, resource, signal, subprocess, sys, time
from pathlib import Path
if len(sys.argv)!=7: raise SystemExit("usage: measure.py primary|independent benchmark|all soft hard output.tsv measurement.json")
mode,scope,soft,hard,out,measure=sys.argv[1:]
if mode not in ("primary","independent") or scope not in ("benchmark","all"): raise SystemExit("bad method")
soft=int(soft);hard=int(hard)
if not 0<soft<hard<=3600: raise SystemExit("bad limits")
cmd=["timeout","--signal=KILL",f"{hard}s","./full26-positives","full26-positive-reps.tsv",mode,scope,str(soft)]
start=time.monotonic()
with Path(out).open("w") as f:
    proc=subprocess.run(cmd,stdout=f,check=False)
elapsed=time.monotonic()-start
stats=resource.getrusage(resource.RUSAGE_CHILDREN)
Path(measure).write_text(json.dumps({"exact_command":cmd,"returncode":proc.returncode,"wall_seconds":elapsed,"user_seconds":stats.ru_utime,"system_seconds":stats.ru_stime,"max_rss_kib_linux":stats.ru_maxrss},sort_keys=True,indent=2)+"\n")
raise SystemExit(proc.returncode if proc.returncode>=0 else 128-proc.returncode)
