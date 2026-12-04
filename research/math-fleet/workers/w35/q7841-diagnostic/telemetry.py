"""Diagnostic logging and bounded child-process monitoring around original invoke."""
import json
import os
from pathlib import Path
import signal
import threading
import time


def atomic_json(path, value):
    temporary=path.with_name(path.name+".tmp."+str(threading.get_ident()))
    temporary.write_text(json.dumps(value,sort_keys=True,indent=2)+"\n")
    temporary.replace(path)


def host_memory():
    result={}
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            key,value=line.split(":",1)
            if key in {"MemTotal","MemAvailable","SwapTotal","SwapFree"}:
                result[key]=int(value.split()[0])*1024
    except (OSError,ValueError):
        pass
    candidates=[Path("/sys/fs/cgroup")]
    try:
        for line in Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::"):
                candidates.insert(0,Path("/sys/fs/cgroup")/line[3:].lstrip("/"))
    except OSError:
        pass
    for base in candidates:
        if (base/"memory.current").exists():
            for key in ("memory.current","memory.max","memory.events","memory.peak"):
                try:
                    raw=(base/key).read_text().strip()
                    result[key]=int(raw) if raw.isdigit() else raw
                except OSError:
                    pass
            break
    return result


def child_ids(pid):
    try:
        return [int(x) for x in Path(f"/proc/{pid}/task/{pid}/children").read_text().split()]
    except (OSError,ValueError):
        return []


def process_snapshot():
    todo=[os.getpid()]
    seen=set()
    rows=[]
    while todo:
        pid=todo.pop()
        if pid in seen:
            continue
        seen.add(pid)
        todo.extend(child_ids(pid))
        try:
            fields=dict(line.split(":",1) for line in Path(f"/proc/{pid}/status").read_text().splitlines() if ":" in line)
            rows.append({"pid":pid,"ppid":int(fields["PPid"]),"name":fields["Name"].strip(),
                         "rss_bytes":int(fields.get("VmRSS","0 kB").split()[0])*1024,
                         "peak_rss_bytes":int(fields.get("VmHWM","0 kB").split()[0])*1024,
                         "threads":int(fields.get("Threads","0"))})
        except (OSError,ValueError,KeyError):
            pass
    disk=os.statvfs(".")
    return {"processes":rows,"rss_sum_bytes":sum(row["rss_bytes"] for row in rows),
            "host_memory":host_memory(),"load_average":os.getloadavg(),
            "disk_available_bytes":disk.f_bavail*disk.f_frsize}


def memory_ceiling(observed):
    limits=[3*1024**3]
    for key,fraction in (("memory.max",0.55),("MemTotal",0.55),("MemAvailable",0.70)):
        value=observed.get(key)
        if isinstance(value,int) and value>0:
            limits.append(int(value*fraction))
    return min(limits)


class Instrumentation:
    def __init__(self, original, results, compile_seconds=300):
        self.original=original
        self.results=Path(results)
        self.compile_seconds=compile_seconds
        self.active=None
        self.signal_handlers={}

    def install_signal_receipts(self):
        def handler(number,frame):
            event={"event":"diagnostic_signal","signal":number,"active":self.active,
                   "snapshot":process_snapshot(),"formal_theorem_verified":False}
            atomic_json(self.results/"signal-receipt.json",event)
            print(json.dumps(event,sort_keys=True),flush=True)
            self.terminate_children(signal.SIGTERM)
            raise SystemExit(128+number)
        for number in (signal.SIGTERM,signal.SIGINT):
            self.signal_handlers[number]=signal.getsignal(number)
            signal.signal(number,handler)

    def restore_signal_handlers(self):
        for number,handler in self.signal_handlers.items():
            signal.signal(number,handler)

    @staticmethod
    def terminate_children(number):
        # Original invoke starts its child in a new session; target only this
        # Python process's direct child groups, never other runner processes.
        for pid in child_ids(os.getpid()):
            try:
                if os.getpgid(pid)==pid:
                    os.killpg(pid,number)
            except ProcessLookupError:
                pass

    def __call__(self,command,cwd,results,label,env,timeout):
        results=Path(results)
        compile_stage=label.startswith("diagnostic-")
        effective_timeout=min(timeout,self.compile_seconds) if compile_stage else timeout
        observed=host_memory()
        ceiling=memory_ceiling(observed) if compile_stage else None
        state={"label":label,"command":command,"cwd":str(cwd),"event":"command_start",
               "original_timeout_seconds":timeout,"effective_timeout_seconds":effective_timeout,
               "rss_ceiling_bytes":ceiling,"resource_basis":observed,
               "diagnostic_only":True,"formal_theorem_verified":False}
        self.active={"label":label,"command":command}
        atomic_json(results/(label+".live.json"),state)
        print(json.dumps(state,sort_keys=True),flush=True)
        stopped=threading.Event()
        started=time.monotonic()
        offsets={"stdout":0,"stderr":0}
        preview_bytes=0
        reason=None
        terminated_at=None

        def observe(final=False):
            nonlocal preview_bytes,reason,terminated_at
            snapshot=process_snapshot()
            snapshot.update(elapsed_seconds=round(time.monotonic()-started,3),label=label)
            with (results/(label+".resources.jsonl")).open("a") as out:
                out.write(json.dumps(snapshot,sort_keys=True)+"\n")
            if ceiling is not None and snapshot["rss_sum_bytes"]>ceiling and reason is None:
                reason="DIAGNOSTIC_RSS_CEILING"
                terminated_at=time.monotonic()
                self.terminate_children(signal.SIGTERM)
                print(json.dumps({"event":"resource_limit_termination","label":label,
                                  "rss_bytes":snapshot["rss_sum_bytes"],"ceiling_bytes":ceiling}),flush=True)
            if terminated_at is not None and time.monotonic()-terminated_at>2:
                self.terminate_children(signal.SIGKILL)
            for stream in offsets:
                path=results/(label+"."+stream+".log")
                if path.exists():
                    with path.open("rb") as handle:
                        handle.seek(offsets[stream]);chunk=handle.read(32768 if final else 8192)
                    offsets[stream]+=len(chunk)
                    if chunk and preview_bytes<2*1024**2:
                        preview_bytes+=len(chunk)
                        for line in chunk.decode("utf-8",errors="replace").splitlines():
                            print("["+label+"/"+stream+"] "+line[:8192],flush=True)
            state.update(elapsed_seconds=snapshot["elapsed_seconds"],latest_snapshot=snapshot,
                         bounded_termination=reason,preview_bytes=preview_bytes)
            atomic_json(results/(label+".live.json"),state)
            return snapshot

        def monitor():
            tick=0
            while not stopped.wait(0.5):
                try:
                    snapshot=observe()
                    tick+=1
                    if tick%20==0:
                        print(json.dumps({"event":"resource_heartbeat","label":label,
                                          "elapsed_seconds":snapshot["elapsed_seconds"],
                                          "rss_sum_bytes":snapshot["rss_sum_bytes"],
                                          "host_memory":snapshot["host_memory"]},sort_keys=True),flush=True)
                except Exception as error:
                    print(json.dumps({"event":"telemetry_error","label":label,"error":str(error)}),flush=True)
        watcher=threading.Thread(target=monitor,daemon=True)
        watcher.start()
        code=None
        try:
            # Execute the unchanged pinned invoke; only its diagnostic time
            # budget is reduced. Proof text, compiler arguments and environment
            # are passed through without alteration.
            code=self.original(command,cwd,results,label,env,effective_timeout)
            return code
        finally:
            stopped.set();watcher.join(timeout=3)
            observe(final=True)
            state.update(event="command_finished",exit_code=code,
                         bounded_termination=reason or ("DIAGNOSTIC_TIME_CEILING" if compile_stage and code==124 else None))
            atomic_json(results/(label+".live.json"),state)
            print(json.dumps({"event":"command_finished","label":label,"exit_code":code,
                              "elapsed_seconds":state["elapsed_seconds"],
                              "bounded_termination":state["bounded_termination"]},sort_keys=True),flush=True)
            self.active=None
