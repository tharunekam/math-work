from pathlib import Path
import subprocess, json, resource, time, datetime, argparse, hashlib, shlex

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument('--source', default='GenericAssembly.lean')
p.add_argument('--label', default='generic-01')
p.add_argument('--timeout', type=int, default=180)
p.add_argument('--threads', type=int, default=1,
               help='Lean worker threads in this one diagnostic process')
args = p.parse_args()
if args.timeout < 1 or args.threads < 1:
    p.error('--timeout and --threads must be positive')
input_source = OUT / args.source
raw = input_source.read_bytes()
snapshot_dir = OUT / 'snapshots'
snapshot_dir.mkdir(exist_ok=True)
source = snapshot_dir / (args.label + '.lean')
if source.exists():
    raise SystemExit('Refusing to overwrite an existing source snapshot: ' + str(source))
source.write_bytes(raw)
shell = (f'source {shlex.quote(str(ROOT / "lean-runtime/env.sh"))}\n'
         f'export LEAN_NUM_THREADS={args.threads}\n'
         f'cd {shlex.quote(str(ROOT / "lean-runtime/formal-conjectures"))}\n'
         f'exec timeout {args.timeout} lake env lean -j{args.threads} -DmaxHeartbeats=2000000 '
         f'-DmaxRecDepth=100000 -Dprofiler=true -Dprofiler.threshold=500 '
         f'{shlex.quote(str(source))}')
cmd = ['bash', str(ROOT/'parallel-system/tools/runtime_lock.sh'), 'shared',
       str(ROOT/'lean-runtime'), '--', 'bash', '-c', shell]
start=time.monotonic()
when=datetime.datetime.now(datetime.timezone.utc).isoformat()
with (OUT/(args.label+'.log')).open('w') as log:
    proc=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
result={'source':str(source),'input_source':str(input_source),'source_sha256':hashlib.sha256(raw).hexdigest(),
        'source_bytes':len(raw),'lean_num_threads':args.threads,'command':cmd,'started_at':when,
        'ended_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'elapsed_seconds':round(time.monotonic()-start,3),'exit_code':proc.returncode,
        'peak_child_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
(OUT/(args.label+'.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
raise SystemExit(proc.returncode if proc.returncode >= 0 else 128 - proc.returncode)
