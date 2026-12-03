"""One monitored pure-Init kernel pilot. Invoke under the shared read-only runtime lock."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import time

HERE=Path(__file__).resolve().parent
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def kbstat(p,key):
    try:
        return int(next(x for x in p.read_text().splitlines() if x.startswith(key+":")).split()[1])
    except (FileNotFoundError,ProcessLookupError,StopIteration):return None

def main():
    source=HERE/"PackedWidePilot.lean"
    native=json.loads((HERE/"native-wide.json").read_text())
    assert digest(source)==native["source_sha256"]
    out=HERE/"kernel"
    out.mkdir()
    deadline=180
    high_rss=3*1024*1024
    low_free=768*1024
    lean=shutil.which("lean")
    argv=[lean,"--json","--profile",str(source)]
    rec={"scope":"One 8192-lane replicated matrix equality; no complete residual or H2 result.",
        "source_sha256_before":digest(source),"native_receipt_sha256":digest(HERE/"native-wide.json"),"exact_argv":argv,
        "compiler_version":subprocess.check_output([lean,"--version"],text=True).strip(),"cwd":str(HERE),
        "deadline_seconds":deadline,"rss_guard_kib":high_rss,"host_memory_headroom_guard_kib":low_free,
        "runtime_lock":"shared and readonly-cache","started":utc()}
    (out/"run.json").write_text(json.dumps(rec,indent=2)+"\n")
    forced=None;peaks=0;free_min=None;last_sample=0
    with (out/"stdout.jsonl").open("wb") as so,(out/"stderr.log").open("wb") as se,(out/"resources.jsonl").open("w") as log:
        before=time.monotonic()
        p=subprocess.Popen(argv,stdout=so,stderr=se,cwd=HERE,start_new_session=True)
        while p.poll() is None:
            elapsed=time.monotonic()-before
            rss=kbstat(Path(f"/proc/{p.pid}/status"),"VmRSS")
            avail=kbstat(Path("/proc/meminfo"),"MemAvailable")
            if rss is not None:peaks=max(peaks,rss)
            if avail is not None:free_min=avail if free_min is None else min(free_min,avail)
            if elapsed-last_sample>=1:
                log.write(json.dumps({"elapsed_s":round(elapsed,3),"rss_kib":rss,"mem_available_kib":avail})+"\n");log.flush();last_sample=elapsed
            if elapsed>deadline:forced="deadline"
            if rss is not None and rss>=high_rss:forced="resident memory guard"
            if avail is not None and avail<=low_free:forced="host headroom guard"
            if forced:
                os.killpg(p.pid,signal.SIGTERM)
                try:p.wait(timeout=3)
                except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
                break
            time.sleep(.10)
        rc=p.wait()
        elapsed=time.monotonic()-before
    msgs=[json.loads(x) for x in (out/"stdout.jsonl").read_text().splitlines()]
    rec.update(finished=utc(),elapsed_seconds=elapsed,exit=rc,stopped_by_runner=forced,
        max_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,sampled_max_rss_kib=peaks,
        lowest_sampled_host_available_kib=free_min,source_sha256_after=digest(source),
        errors=[m.get("data") for m in msgs if m["severity"]=="error"],warnings=[m.get("kind") for m in msgs if m["severity"]=="warning"],
        guard=[m.get("data") for m in msgs if "packedWideBatch" in m.get("data","") and m["severity"]=="information"],
        proofs_profile=[m.get("data") for m in msgs if m.get("data","").startswith("type checking took")],
        logs={p.name:digest(p) for p in [out/"stdout.jsonl",out/"stderr.log",out/"resources.jsonl"]})
    (out/"run.json").write_text(json.dumps(rec,indent=2)+"\n")
    print(json.dumps({k:rec[k] for k in ("exit","stopped_by_runner","elapsed_seconds","max_rss_kib","errors","warnings","proofs_profile","guard")},indent=2))
    raise SystemExit(0 if rc==0 and rec["errors"]==[] else 1)

if __name__=="__main__":main()
