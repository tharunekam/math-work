"""Read the exact scoped checker samples and attribute memory threshold crossings to monitored processes."""
import argparse
import base64
import gzip
import hashlib
import json
from datetime import datetime
from pathlib import Path

def stamp(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00")).timestamp()

def analyze(directory):
    receipt = json.loads((directory/"github-artifact.json").read_bytes())
    outcome = json.loads((directory/"timeline-and-source.json").read_bytes())
    sample_name = "scope-samples.jsonl"
    stored = directory/sample_name
    if stored.exists():
        raw = stored.read_bytes()
    else:
        raw = gzip.decompress((directory/(sample_name+".gz")).read_bytes())
    raw_sha = hashlib.sha256(raw).hexdigest()
    if raw_sha != receipt["member_sha256"][sample_name]:
        raise ValueError("scope sample stream differs from authenticated original ZIP")
    samples = [json.loads(line) for line in raw.splitlines() if line]
    if len(samples) != outcome["samples"]:
        raise ValueError("unexpected number of scope samples")
    cap = int(samples[0]["counters"]["memory.max"])
    start = stamp(samples[0]["utc"])
    proof_start = stamp(outcome["first_guarded_utc"])
    previous = None
    all_keys = set()
    counter_keys = set()
    process_keys = set()
    per_pid = {}
    cpu_values = []
    points = []
    for s in samples:
        absolute = stamp(s["utc"])
        if previous is not None and absolute < previous:
            raise ValueError("sample order changed")
        previous = absolute
        c = s["counters"]
        if s["scope"] != outcome["scope"] or int(c["memory.max"]) != cap or int(c["memory.swap.max"]) != 0:
            raise ValueError("sample scope or limits changed")
        all_keys.update(s)
        counter_keys.update(c)
        guarded = []
        for p in s["lean"]:
            process_keys.update(p)
            pid = p["pid"]
            proc = per_pid.setdefault(pid, {"pid":pid, "first_utc":s["utc"],"last_utc":s["utc"],
                                           "commands":set(), "peak_observed_rss_kib":0,
                                           "min_threads":int(p["threads"]), "max_threads":int(p["threads"]),
                                           "observations":0})
            proc["last_utc"] = s["utc"]
            proc["commands"].add(tuple(p["arguments"]))
            proc["observations"] += 1
            proc["min_threads"] = min(proc["min_threads"], int(p["threads"]))
            proc["max_threads"] = max(proc["max_threads"], int(p["threads"]))
            if p["rss"]:
                proc["peak_observed_rss_kib"] = max(proc["peak_observed_rss_kib"], int(p["rss"].split()[0]))
            if any("OMASubmission_" in x for x in p["arguments"]):
                guarded.append(pid)
            for field in ("utime","stime","cpu_time","cpu.stat"):
                if field in p:
                    cpu_values.append([s["utc"],pid,field,p[field]])
        if "cpu.stat" in c:
            cpu_values.append([s["utc"],None,"cpu.stat",c["cpu.stat"]])
        mem=c.get("memory.stat",{})
        ev=c.get("memory.events",{})
        points.append({"utc":s["utc"],"scope_s":round(absolute-start,3),"guarded_s":round(absolute-proof_start,3),
                       "charged_bytes":int(c["memory.current"]),"high_water_bytes":int(c["memory.peak"]),
                       "anonymous_bytes":mem.get("anon"),"file_bytes":mem.get("file"),"kernel_bytes":mem.get("kernel"),
                       "swap_bytes":int(c["memory.swap.current"]),"max_events":ev.get("max"),
                       "oom":ev.get("oom"),"oom_kill":ev.get("oom_kill"),"guarded_pids":guarded})
    crossings = {}
    for percent in (50,70,80,85,90,95,98,99,100):
        crossings[str(percent)]={}
        for k in ("charged_bytes","high_water_bytes"):
            crossings[str(percent)][k] = next((p for p in points if p[k]*100 >= percent*cap),None)
    ref = 0
    series = []
    for s in points:
        if s["scope_s"] >= ref:
            series.append(s)
            ref += 60
    if series[-1] != points[-1]:
        series.append(points[-1])
    for proc in per_pid.values():
        proc["commands"] = [list(c) for c in sorted(proc["commands"])]
    packed = gzip.compress(raw, compresslevel=9,mtime=0)
    return {"official_run":receipt["run"],"official_job":receipt["job"],"source_sha256":outcome["source_sha256"],
            "charged_limit_bytes":cap,"sample_count":len(points),"scope":outcome["scope"],
            "first_scope_utc":points[0]["utc"],"guarded_start_utc":outcome["first_guarded_utc"],
            "guarded_end_utc":outcome["last_guarded_utc"],"official_verdict":outcome["official_verdict"],
            "memory_events":outcome["memory_events"],"crossings_percent_of_cap":crossings,
            "peak_sampled_current":max(points,key=lambda p:p["charged_bytes"]),
            "first_nonzero_cap_event":next((p for p in points if p["max_events"]),None),
            "minute_samples":series,"processes":list(per_pid.values()),"recorded_sample_fields":sorted(all_keys),
            "recorded_process_fields":sorted(process_keys),"recorded_cgroup_fields":sorted(counter_keys),
            "available_cpu_observations":cpu_values,"cpu_note":"The official observer did not record CPU time or cgroup cpu.stat."
            if not cpu_values else "All available CPU counter observations follow.",
            "sample_member_sha256":raw_sha,"sample_member_bytes":len(raw),
            "sample_gzip_sha256":hashlib.sha256(packed).hexdigest(),"sample_gzip_bytes":len(packed)},packed

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    args=parser.parse_args()
    report,packed=analyze(args.directory)
    (args.directory/"trajectory.json").write_text(json.dumps(report,indent=2)+"\n")
    (args.directory/"original-scope-samples.jsonl.gz").write_bytes(packed)
    print("W40_TRAJECTORY_JSON "+json.dumps(report,separators=(",",":")))
    encoded=base64.b64encode(packed).decode("ascii")
    for n in range(0,len(encoded),6000):
        print("W40_AUTHENTICATED_SAMPLES "+str(n//6000)+" "+encoded[n:n+6000])
