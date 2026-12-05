"""Run the positive-gap check under a one-GiB address limit and a two-minute timeout."""
import hashlib
import json
import pathlib
import resource
import subprocess
import sys
import time

root = pathlib.Path(__file__).resolve().parent
packet = pathlib.Path(sys.argv[1])
mode = sys.argv[2]
raw = packet.read_bytes()
proof = json.loads(raw)
marks = proof['marks']
d = proof['coefficient']
h = proof['horizon']
if not (type(d) is int and d > 0 and type(h) is int and h >= 0
        and len(marks) == 2**h+1 and all(type(v) is int and v >= 0 for v in marks)
        and all(a < b for a, b in zip(marks, marks[1:]))):
    raise ValueError("invalid witness structure")
if not all(marks[2**k] <= d*(k+1)*4**k for k in range(h+1)):
    raise ValueError("dyadic cap violation")
if mode == 'pilot':
    marks = [a for a in marks if a < 3*2**22]
    width = 2**22
elif mode == 'full' or mode == 'corrupt':
    width = 2**25
    if mode == 'corrupt':
        assert marks[:4] == [0,1,3,7]
        marks[2] = 2
else:
    raise ValueError("choose pilot, full or corrupt")

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (118,120))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))

cmd = [str(root/'check'),str(width),'12']
print(f"mode {mode} source_sha256 {hashlib.sha256(raw).hexdigest()} width {width} radix 4096", flush=True)
mark_stream = '\n'.join(map(str,marks))+'\n'
print(f"input_marks_sha256 {hashlib.sha256(mark_stream.encode()).hexdigest()}", flush=True)
if mode == 'corrupt':
    print("input change: a[2] = 2, formerly 3", flush=True)
start = time.monotonic()
result = subprocess.run(cmd,input=mark_stream,text=True,timeout=120,preexec_fn=limits)
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"exit {result.returncode} wall_s {time.monotonic()-start:.6f} user_s {usage.ru_utime:.6f} "
      f"sys_s {usage.ru_stime:.6f} maxrss_kib {usage.ru_maxrss}",flush=True)
sys.exit(result.returncode)
