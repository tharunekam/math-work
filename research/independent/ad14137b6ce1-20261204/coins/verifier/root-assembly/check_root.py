"""Check named transfer auxiliaries, preserving the exclusive runtime lock."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
import json, re, subprocess, sys

base = Path(__file__).resolve().parent
runtime = base.parents[2] / 'verifier'
staging = runtime / 'scratch-modules'
module = sys.argv[1]
assert module in {'CoinFirstDeparture', 'AlignedCoinCover', 'CoinRootReduction', 'GuardedCoinMasks', 'GuardedCoinBridge', 'SignedCoinContradiction', 'CorridorInduction', 'CoinCorridorReduction', 'WeightedEndpointBounds', 'WeightedBinaryMoments', 'SignedCenterTransfer', 'CoinCenterAndWeights'}
source = base / f'{module}.lean'
staged = staging / source.name
obj = staging / 'out' / f'{module}.olean'
log = base / f'{module}.log'
digest = lambda p: sha256(p.read_bytes()).hexdigest()
dependencies = {}
for name in re.findall(r'^import (\S+)', source.read_text(), re.M):
    if name.startswith('Mathlib'):
        continue
    if name == 'ProtectedCoinMasks':
        dep_source = base.parent / 'ProtectedCoinMasks.lean'
        receipt_path = base.parent / 'kernel-receipt.json'
    elif name == 'FailedMaskTransfer':
        dep_source = base / f'{name}.lean'
        receipt_path = base / 'transfer-receipt.json'
    elif name == 'FractionalCoinTransfer':
        dep_source = base.parent / 'mask-transfer' / f'{name}.lean'
        receipt_path = base.parent / 'mask-transfer' / f'{name}-receipt.json'
    elif name == 'NoTwoCoinRay':
        dep_source = base.parent / 'rank-two' / f'{name}.lean'
        receipt_path = base.parent / 'rank-two' / f'{name}-receipt.json'
    elif name == 'SeparatedCoinMasks':
        dep_source = base.parent / 'separated' / f'{name}.lean'
        receipt_path = base.parent / 'separated' / 'full-receipt.json'
    elif name == 'CorridorBinArithmetic':
        dep_source = base.parent / 'bin-certificates' / f'{name}.lean'
        receipt_path = base.parent / 'bin-certificates' / f'{name}-receipt.json'
    elif name in {'OneSidedWitness', 'OneSidedMasks'}:
        dep_source = base.parent / 'one-sided-bridge' / f'{name}.lean'
        receipt_path = base.parent / 'one-sided-bridge' / f'{name}-receipt.json'
    else:
        dep_source = base / f'{name}.lean'
        receipt_path = base / f'{name}-receipt.json'
    rec = json.loads(receipt_path.read_text())
    assert rec['exit_code'] == 0
    assert digest(dep_source) == rec.get('source_sha256', rec.get('lean_source_sha256'))
    assert digest(staging / 'out' / f'{name}.olean') == rec['olean_sha256']
    dependencies[name] = {'receipt_sha256': digest(receipt_path),
                          'source_sha256': digest(dep_source),
                          'olean_sha256': rec['olean_sha256']}
copyfile(source, staged)
command = [str(runtime / 'run.sh'), 'probe', module]
start = datetime.now(timezone.utc).isoformat()
with log.open('w') as output:
    result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT, timeout=600)
print(log.read_text(), end='', flush=True)
if result.returncode:
    raise SystemExit(result.returncode)
assert digest(source) == digest(staged)
reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log.read_text(), re.S))
for name in re.findall(r"'([^']+)' does not depend on any axioms", log.read_text()):
    reports[name] = ''
names = re.findall(r'^#print axioms (\S+)', source.read_text(), re.M)
assert names and set(names) == set(reports)
axioms = {name: [x.strip() for x in value.split(',') if x.strip()]
          for name, value in reports.items()}
assert all(set(value) <= {'propext', 'Classical.choice', 'Quot.sound'}
           for value in axioms.values())
pins = json.loads((runtime / 'pins.json').read_text())
record = {'scope': 'original statement reduction and assembly support for MO489584',
          'root_verdict': None, 'exit_code': 0, 'start_utc': start,
          'finish_utc': datetime.now(timezone.utc).isoformat(), 'command': command,
          'lean': pins['lean_version'], 'formal_conjectures': pins['fc_commit'],
          'mathlib': pins['package_revisions']['mathlib'],
          'axioms': axioms, 'source_sha256': digest(source),
          'compiled_source_sha256': digest(staged), 'olean_sha256': digest(obj),
          'log_sha256': digest(log), 'dependencies': dependencies}
(base / f'{module}-receipt.json').write_text(json.dumps(record, indent=2) + '\n')
