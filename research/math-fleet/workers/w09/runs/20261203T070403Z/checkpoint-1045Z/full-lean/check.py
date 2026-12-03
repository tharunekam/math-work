"""Kernel check an isolated source using the session's locked, pinned runtime."""
from pathlib import Path
import subprocess, os, json, sys, hashlib, time, datetime
here = Path(__file__).resolve().parent
rt = here.parents[1] / 'lean-runtime'
formal = rt / 'formal'
manifest = json.loads((formal/'lake-manifest.json').read_text())
paths = [here,here.parent/'root-lean',here.parent/'scalar-lean',here.parent/'uniform',here.parent/'uniform/lean-dev',here.parent/'contraction-lean'] + [formal/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in manifest['packages']] + [formal/'.lake/build/lib/lean']
src = here / sys.argv[1]
stem = src.with_suffix('')
workrunner = here/'dev/run-readonly' if '--dev' in sys.argv or sys.argv[1].startswith('dev/') else rt/'run'
cmd = [str(workrunner), 'lean', '-j1', '-R', str(here), '-o', str(stem.with_suffix('.olean')), str(src)]
started = time.monotonic()
waits = 0
while True:
    tick = time.monotonic()
    result = subprocess.run(cmd, cwd=formal, env={**os.environ, 'LEAN_PATH':os.pathsep.join(map(str,paths))}, capture_output=True)
    elapsed = time.monotonic() - tick
    if result.returncode == 1 and 29 <= elapsed < 65 and not result.stdout and not result.stderr:
        waits += 1
        print('The runtime lock is busy. Waiting for the next turn.', flush=True)
        continue
    break
log = result.stdout + result.stderr
stem.with_suffix('.log').write_bytes(log)
print(log.decode(), flush=True)
summary = dict(lock_timeouts=waits, exit_code=result.returncode, elapsed_s=round(time.monotonic()-started,2), finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), cmd=cmd, source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(), log_sha256=hashlib.sha256(log).hexdigest(), lean_version='4.33.1', mathlib='0df444a360eaa60ab8c11dca51a86af692955474')
stem.with_suffix('.check.json').write_text(json.dumps(summary, indent=2)+'\n')
print(json.dumps(summary))
sys.exit(result.returncode)
