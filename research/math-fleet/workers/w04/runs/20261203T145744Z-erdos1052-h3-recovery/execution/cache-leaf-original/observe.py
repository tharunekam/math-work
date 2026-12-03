"""Run the authorized genuine Lake command, recording native process telemetry and supplied Lean arguments."""
from pathlib import Path
import datetime
import json
import os
import resource
import signal
import shutil
import subprocess
import sys
import time

out=Path(sys.argv[1])
modules={
    "R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.lean",
    "R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1.lean",
    "R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H2_R1.lean",
}
started=time.monotonic()
with (out/"lake.log").open("xb") as log, (out/"resources.jsonl").open("x") as metrics:
    proc=subprocess.Popen(sys.argv[2:],stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
    confirmed=False
    wrong_settings=False
    while True:
        rows={}
        for f in Path("/proc").glob("[0-9]*/stat"):
            try:
                line=f.read_text().rsplit(")",1)[1].split()
                rows[int(f.parent.name)]=(int(line[1]),int(line[21])*os.sysconf("SC_PAGE_SIZE")//1024,int(line[11])+int(line[12]))
            except (OSError,ValueError,IndexError):
                pass
        own={proc.pid}
        while True:
            more=own|{i for i,r in rows.items() if r[0] in own}
            if own==more:break
            own=more
        compilers=[]
        for i in own:
            try:
                p=Path("/proc")/str(i)
                args=[s.decode(errors="replace") for s in (p/"cmdline").read_bytes().strip(b"\0").split(b"\0")]
                if Path(args[0]).name!="lean" or not any(Path(s).name in modules for s in args):continue
                counts={k:v.strip() for k,v in (x.split(":",1) for x in (p/"status").read_text().splitlines() if ":" in x) if k in ("VmRSS","VmHWM","Threads")}
                flags=[s for s in args if s.startswith("--threads") or (s.startswith("-j") and not s.startswith("--"))]
                uses_default=not flags
                confirmed |= uses_default
                if not uses_default and not wrong_settings:
                    wrong_settings=True
                    os.killpg(proc.pid,signal.SIGTERM)
                obj={"pid":i,"default_thread_args":uses_default,"argv":args,**counts}
                compilers.append(obj)
            except (OSError,IndexError):
                pass
        vals=[r for i,r in rows.items() if i in own]
        mem=dict(x.split(":",1) for x in Path("/proc/meminfo").read_text().splitlines())
        oom=next((int(s.split()[1]) for s in Path("/proc/vmstat").read_text().splitlines() if s.startswith("oom_kill ")),None)
        v={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"elapsed_s":round(time.monotonic()-started,2),"group_rss_kib":sum(x[1] for x in vals),"group_live_cpu_s":sum(x[2] for x in vals)/os.sysconf("SC_CLK_TCK"),"available_memory":mem["MemAvailable"].strip(),"host_oom_kill_count":oom,"disk_free_MiB":shutil.disk_usage(out).free//1048576,"target_compilers":compilers,"confirmed_requested_setting":confirmed,"mismatched_setting":wrong_settings,"exit":proc.poll()}
        if v["exit"] is not None:v["waited_child_peak_rss_kib"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        metrics.write(json.dumps(v)+"\n");metrics.flush()
        if v["exit"] is not None:break
        try:proc.wait(timeout=5)
        except subprocess.TimeoutExpired:pass
sys.exit(3 if wrong_settings or (v["exit"]==0 and not confirmed) else v["exit"])
