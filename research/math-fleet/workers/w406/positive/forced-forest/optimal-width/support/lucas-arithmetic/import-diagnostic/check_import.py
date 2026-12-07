"""Record an import-only Lean probe and passive process resource counters."""

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


workspace = Path('/workspace/scratch/6a9c5f33a3f9')
root = workspace / 'w406-native/intake-r3/retained-prime-modules'
diagnostic = root / 'import-diagnostic'
lean = workspace / 'native-lean/toolchains/lean-4.33.1-linux/bin/lean'
source = diagnostic / 'ImportOnly.lean'
paths = (workspace / 'native-lean/package-paths.txt').read_text().strip()
environment = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + paths)
command = [str(lean), '-j', '1', '-M', '512', '--root=' + str(root),
           '-DwarningAsError=true', str(source)]
started = datetime.now(timezone.utc).isoformat()
start = time.monotonic()
samples = []
timed_out = False
with (diagnostic / 'stdout.log').open('wb') as stream:
    process = subprocess.Popen(command, cwd=root, env=environment,
                               stdout=stream, stderr=subprocess.STDOUT)
    while process.poll() is None:
        sample = {'wall_seconds': time.monotonic() - start}
        for filename in ('stat', 'io', 'wchan', 'schedstat'):
            try:
                sample[filename] = (Path('/proc') / str(process.pid) / filename).read_text()
            except OSError as error:
                sample[filename] = type(error).__name__
        samples.append(sample)
        if time.monotonic() - start >= 300:
            timed_out = True
            process.kill()
            process.wait()
            break
        time.sleep(5)
record = {
    'started_utc': started,
    'finished_utc': datetime.now(timezone.utc).isoformat(),
    'scope': 'Import-only diagnostic with an explicitly flushed stdout marker',
    'command': command,
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'compiler_sha256': hashlib.sha256(lean.read_bytes()).hexdigest(),
    'wall_limit_seconds': 300,
    'wall_seconds': time.monotonic() - start,
    'exit': process.returncode,
    'timed_out': timed_out,
    'stdout': (diagnostic / 'stdout.log').read_text(errors='replace'),
    'samples': samples,
}
(diagnostic / 'receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({key: value for key, value in record.items() if key != 'samples'}), flush=True)
