"""Run one bounded dimension-32 slice scanner and record measured child resources."""
import json, pathlib, resource, subprocess, sys, time
if len(sys.argv) != 6:
    raise SystemExit("usage: full32-measure.py pilot|shard count id soft_seconds basename")
mode, count, ident, soft, out = sys.argv[1:]
limit = 256 * 1024 * 1024
def cap():
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
cmd = ["timeout","--signal=KILL","120s","./full32-slice","full32-slopes.tsv",mode,count,ident,soft]
start = time.monotonic()
with open(out + ".tsv","w") as dst, open(out + ".stderr","w") as err:
    rc = subprocess.run(cmd, stdout=dst, stderr=err, preexec_fn=cap).returncode
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
receipt = {"command":cmd,"returncode":rc,"wall_seconds":time.monotonic()-start,
           "maxrss_kib":usage.ru_maxrss,"rlimit_as_bytes":limit,"hard_timeout_seconds":120}
pathlib.Path(out + "-measure.json").write_text(json.dumps(receipt,indent=2)+"\n")
raise SystemExit(rc)
