"""Run the auxiliary against the private checker project and capture its receipt."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import re
import subprocess
import time

base = Path(__file__).resolve().parent
runtime = base.parents[1] / 'verifier'
source = base / 'ProtectedCoinMasks.lean'
staged = runtime / 'scratch-modules' / source.name
module = source.stem

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

staged.write_bytes(source.read_bytes())
command = [str(runtime / 'run.sh'), 'probe', module]
started = datetime.now(timezone.utc)
clock = time.monotonic()
log = base / 'kernel.log'
attempt_dir = base / 'attempts'
attempt_dir.mkdir(exist_ok=True)
current_receipt = base / 'kernel-receipt.json'
status_file = base / 'kernel-status.json'
status_file.write_text(json.dumps({'status': 'waiting for runtime lock or compiling', 'started': started.isoformat(), 'source_sha256': sha(source)}, indent=2) + '\n')
for number in range(1, 5):
    with log.open('w') as sink:
        result = subprocess.run(command, stdout=sink, stderr=subprocess.STDOUT)
    if result.returncode != 75:
        break
    record = {'attempt': number, 'status': 'exclusive lock contention', 'time': datetime.now(timezone.utc).isoformat(), 'exit_code': 75, 'source_sha256': sha(source)}
    (attempt_dir / (started.strftime('%H%M%S') + '-' + str(number) + '.json')).write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(record), flush=True)
if result.returncode == 75:
    status_file.write_text(json.dumps(record, indent=2) + '\n')
    raise SystemExit(75)
text = log.read_text()
pattern = r"'IndependentCoins489584\.(augment_digit|protect_mask)' depends on axioms: \[([^\]]*)\]"
reports = {name: [x.strip() for x in axioms.split(',')] for name, axioms in re.findall(pattern, text, re.S)}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
passed = result.returncode == 0 and len(reports) == 2 and all(set(v) <= allowed for v in reports.values())
pins = json.loads((runtime / 'pins.json').read_text())
object_path = runtime / 'scratch-modules' / 'out' / (module + '.olean')
receipt = {
    'scope': 'conditional finite dyadic augmentation auxiliary',
    'theorems': ['IndependentCoins489584.augment_digit', 'IndependentCoins489584.protect_mask'],
    'accepted_auxiliary': passed,
    'root_verdict': None,
    'axiom_reports': reports,
    'command': command,
    'actual_lean_command': ['lean', '-R', str(runtime / 'scratch-modules'), '-o', str(object_path), str(staged)],
    'shared_exclusive_lock': '/workspace/scratch/993f2fea07fd/lean-env/runtime.lock',
    'start_utc': started.isoformat(),
    'finish_utc': datetime.now(timezone.utc).isoformat(),
    'seconds': round(time.monotonic()-clock, 3), 'exit_code': result.returncode,
    'lean': pins['lean_version'], 'formal_conjectures': pins['fc_commit'], 'mathlib': pins['package_revisions']['mathlib'],
    'archived_source': 'resume-rankstep/RankStep.lean',
    'archived_revision': '0c85459471dfc82f508c9618e60c389e7eba0c18',
    'staged_statement': json.loads((base/'source-evidence.json').read_text()),
    'lean_source_sha256': sha(source), 'compiled_source_sha256': sha(staged), 'log_sha256': sha(log),
    'olean_sha256': sha(object_path) if passed else None,
}
assert sha(source) == sha(staged)
current_receipt.write_text(json.dumps(receipt,indent=2)+'\n')
status_file.write_text(json.dumps({'status': 'accepted auxiliary' if passed else 'compiler check failed', 'source_sha256': sha(source), 'finish_utc': receipt['finish_utc']}, indent=2) + '\n')
print(json.dumps({k:receipt[k] for k in ['accepted_auxiliary','exit_code','axiom_reports','seconds']}))
raise SystemExit(0 if passed else max(1,result.returncode))
