"""Monitor a single, source-bound Lake build inside its own execution namespace."""
import datetime as dt
import json
import os
import subprocess
import sys
import time
from pathlib import Path

r = Path("/workspace/scratch/9b970b7031c0/lean-runtime")
fc = r / "formal"
out = Path(__file__).resolve().parent
cmd = sys.argv[1:]
work = out.parent / "candidate"
clock = lambda: dt.datetime.now(dt.timezone.utc).isoformat()
meta = {"command":cmd,"cwd":str(work),"start":clock(),"ticks_per_second":os.sysconf("SC_CLK_TCK"),
        "lean_num_threads":os.environ.get("LEAN_NUM_THREADS"),"mode":"official checker"}
(out/"start.json").write_text(json.dumps(meta,indent=2)+"\n")
def read_file(path):
    try:
        return Path(path).read_text()
    except (OSError, UnicodeError):
        return ""
def fields(string):
    return {k.strip():v.strip() for line in string.splitlines() if ":" in line
            for k,v in [line.split(":",1)]}
def snapshot(pgid):
    procs=[]
    for proc in sorted(Path("/proc").glob("[0-9]*")):
        stat=read_file(proc/"stat")
        if not stat: continue
        st=stat[stat.rfind(")")+2:].split()
        if len(st)<22: continue
        # This private namespace contains only the checker harness and its descendants.
        if int(proc.name) == os.getpid(): continue
        s=fields(read_file(proc/"status"));io=fields(read_file(proc/"io"))
        try:exe=Path(os.readlink(proc/"exe")).name
        except OSError:exe=s.get("Name")
        names=read_file(proc/"cmdline").split("\0")
        lean_source=[a for a in names if a.endswith(".lean") and a.startswith(str(fc))]
        procs.append({"pid":int(proc.name),"parent":int(st[1]),"pgid":int(st[2]),"exe":exe,"state":st[0],
            "source":lean_source,"cpu_user_ticks":int(st[11]),"cpu_system_ticks":int(st[12]),
            "minor_faults":int(st[7]),"major_faults":int(st[9]),"wait_channel":read_file(proc/"wchan").strip(),
            "threads":s.get("Threads"),"rss":s.get("VmRSS"),"rss_peak":s.get("VmHWM"),
            "rss_anon":s.get("RssAnon"),"rss_file":s.get("RssFile"),"io":io})
    vm=read_file("/proc/vmstat").splitlines()
    return {"utc":clock(),"elapsed_s":round(time.monotonic()-tic,2),"processes":procs,
      "machine_available_kB":fields(read_file("/proc/meminfo")).get("MemAvailable"),
      "machine_oom_kill":next((x for x in vm if x.startswith("oom_kill ")),"")}
with (out/"check.stdout").open("w") as so,(out/"check.stderr").open("w") as se,(out/"process.jsonl").open("w") as l:
    tic=time.monotonic()
    p=subprocess.Popen(cmd,cwd=work,stdout=so,stderr=se,start_new_session=True)
    while True:
        l.write(json.dumps(snapshot(p.pid))+"\n");l.flush()
        try:
            code=p.wait(timeout=15)
            break
        except subprocess.TimeoutExpired:
            pass
    (out/"end.json").write_text(json.dumps({"utc":clock(),"exit_code":code,
        "elapsed_seconds":round(time.monotonic()-tic,2)},indent=2)+"\n")
    sys.exit(code)
