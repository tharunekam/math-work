from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import subprocess
import time

root = Path(__file__).resolve().parents[2]
source = Path(__file__).with_name('GaussianConjugation.lean')
command = ['timeout', '180', 'runtime/lean', str(source)]
before = source.read_bytes()
started = datetime.now(timezone.utc).isoformat()
clock = time.monotonic()
process = subprocess.run(command, cwd=root, text=True, capture_output=True)
receipt = {
    'source': str(source),
    'source_sha256': hashlib.sha256(before).hexdigest(),
    'source_unchanged_during_check': before == source.read_bytes(),
    'command': command,
    'started_at': started,
    'elapsed_seconds': time.monotonic() - clock,
    'exit_code': process.returncode,
    'stdout': process.stdout,
    'stderr': process.stderr,
    'lean_version': '4.33.1',
    'mathlib_revision': '0df444a360eaa60ab8c11dca51a86af692955474',
    'formal_conjectures_revision': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'scope': 'Gaussian conjugation factorization and prime-support helper only. No root solution or official checker acceptance.',
}
path = Path(__file__).with_name('kernel-check.json')
if path.exists():
    old = path.read_bytes()
    prior = path.with_name('kernel-check-prior-' + hashlib.sha256(old).hexdigest()[:12] + '.json')
    if not prior.exists():
        prior.write_bytes(old)
path.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
raise SystemExit(process.returncode)
