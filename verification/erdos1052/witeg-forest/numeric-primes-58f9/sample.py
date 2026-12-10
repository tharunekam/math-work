#!/usr/bin/env python3
"""Read-only observation of stock execution. No command lines or environment variables logged."""
from pathlib import Path
import datetime, json, os, shutil, signal, sys, time

def read(path):
    try:
        return Path(path).read_text().strip()
    except OSError:
        return ""

def fields(path):
    out = {}
    for line in read(path).splitlines():
        pair = line.replace(":", "").split()
        if len(pair) > 1 and pair[1].isdecimal():
            out[pair[0]] = int(pair[1])
    return out

def collect(workdir, baseline, started):
    mem = fields("/proc/meminfo")
    cg = Path("/sys/fs/cgroup")
    events = fields(cg / "memory.events")
    procs = []
    for entry in Path("/proc").iterdir():
        if not entry.name.isdecimal():
            continue
        name = read(entry / "comm")
        if name not in {"lean", "lake", "leanchecker"}:
            continue
        data = fields(entry / "status")
        stat = read(entry / "stat").split()
        if len(stat) < 24:
            continue
        # Count only the fixed, whitespace-free process names above.
        procs.append(dict(name=name, pid=int(entry.name), rss_kib=data.get("VmRSS"),
                          hwm_kib=data.get("VmHWM"), major_faults=int(stat[11]),
                          cpu_ticks=int(stat[13]) + int(stat[14])))
    return dict(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                elapsed_s=round(time.monotonic() - started, 3), phase="stock",
                free_disk_bytes=shutil.disk_usage(workdir).free,
                available_kib=mem.get("MemAvailable"), swap_free_kib=mem.get("SwapFree"),
                cgroup={k:read(cg / ("memory." + k)) or None for k in ("current","peak","max")},
                memory_events=events, event_delta={k:v-baseline[k] for k,v in events.items() if k in baseline},
                cpu_ticks_per_second=os.sysconf("SC_CLK_TCK"), processes=procs)

def main():
    root = Path(sys.argv[1])
    started = time.monotonic()
    owner = os.getppid()
    baseline = fields("/sys/fs/cgroup/memory.events")
    with (root / "result/stock-resources.jsonl").open("a") as log:
        while os.getppid() == owner:
            try:
                row = json.dumps(collect(root, baseline, started), separators=(",", ":"))
                print("H3_SAMPLE", row, flush=True)
                print(row, file=log, flush=True)
            except (OSError, ValueError) as e:
                print("H3_SAMPLE unavailable", type(e).__name__, flush=True)
            time.sleep(30)

if __name__ == "__main__":
    main()
