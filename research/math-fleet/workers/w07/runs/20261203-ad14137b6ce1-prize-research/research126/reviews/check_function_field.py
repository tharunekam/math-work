"""Independent root rerun of the frozen all-sign three-place census."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[2]
source = root / 'research126/experiments/function-field-three.py'
before = source.read_bytes()
sha = hashlib.sha256(before).hexdigest()
expected = 'c5e8942f1a09b83f567e684f812cf4bc5dfa2bc9ce862852f4f440a99b0f3c04'
assert sha == expected, (sha, expected)
command = [sys.executable, '-B', source.name, '--ignore-signs']
started = datetime.now(timezone.utc).isoformat()
clock = time.monotonic()
run = subprocess.run(command, cwd=source.parent, text=True, capture_output=True, timeout=60)
result = json.loads(run.stdout) if run.returncode == 0 else None
unchanged = source.read_bytes() == before
receipt = {
    'schema_version': 1,
    'reviewer': 'root',
    'command': command,
    'cwd': str(source.parent),
    'started_at': started,
    'finished_at': datetime.now(timezone.utc).isoformat(),
    'elapsed_seconds': time.monotonic() - clock,
    'source_sha256': sha,
    'source_unchanged': unchanged,
    'exit_code': run.returncode,
    'stdout_sha256': hashlib.sha256(run.stdout.encode()).hexdigest(),
    'stdout': run.stdout,
    'stderr': run.stderr,
    'result': result,
    'review_scope': 'Exact Fraction arithmetic census and source inspection, not a Lean proof or the Erdős root. Root checked K4 normalization, monomial shape completeness, quotient-plane seed enumeration, independent T/U/V handling of free coefficient lines, and the negative proportional-edge obstruction.',
    'census_pass': bool(run.returncode == 0 and unchanged and result and
        result['shapes'] == 37 and result['cycleSeeds'] == 84 and
        result['K5OrientationsBeforeVertexTest'] == 96 and
        result['opposedProportionalEdgePair'] == 96),
}
out = Path(__file__).with_name('function-field-independent-receipt.json')
out.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({k: v for k, v in receipt.items() if k not in {'stdout', 'result'}}))
assert receipt['census_pass']
