"""Compile the 48 exact integer-coordinate checks with one pinned Lean process at a time."""
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import time

folder = Path(__file__).resolve().parent
binary = folder.parents[2] / 'checker-runtime' / 'lean' / 'bin' / 'lean'
version = subprocess.check_output([str(binary), '--version'], text=True).strip()
assert '4.33.1' in version
environment = {**os.environ, 'LEAN_PATH': str(folder)}
digest = lambda p: sha256(p.read_bytes()).hexdigest()
names = ['PlanarCoordinatesData', *[f'PlanarCoordinatesRows{i}' for i in range(24)], 'PlanarCoordinates']
records = []
audit = folder / 'coordinate-kernel.json'
for name in names:
    source = folder / (name + '.lean')
    product = folder / (name + '.olean')
    start = time.monotonic()
    finished = subprocess.run([str(binary), '-j1', '-M750', '-o', str(product), source.name],
                    cwd=folder, env=environment, capture_output=True)
    stdout = finished.stdout + finished.stderr
    (folder / (name + '.log')).write_bytes(stdout)
    record = {'module': name, 'source_sha256': digest(source), 'exit_code': finished.returncode,
              'elapsed_seconds': round(time.monotonic() - start, 3), 'stdout': stdout.decode()}
    if finished.returncode == 0:
        record['olean_sha256'] = digest(product)
    records.append(record)
    audit.write_text(json.dumps({'lean': version, 'point_data_sha256': digest(folder.parent / 'boundary/planar-points.json'),
        'input_modules': {m: digest(folder / (m + '.lean')) for m in ['PlanarBits','PlanarData']},
        'checked': records}, indent=2) + '\n')
    print(name,finished.returncode,record['elapsed_seconds'],stdout.decode()[:500],flush=True)
    if finished.returncode != 0:
        raise SystemExit(1)
probe = folder / 'PlanarCoordinatesAudit.lean'
probe.write_text('import PlanarCoordinates\n#print axioms W386Planar.x_strict\n#print axioms W386Planar.area_ne_zero\n#print axioms W386Planar.model_eq_orientation\n')
final = subprocess.run([str(binary), '-j1', '-M500', probe.name],cwd=folder, env=environment, capture_output=True, check=True)
assert all(s in final.stdout.decode() for s in ['x_strict','area_ne_zero','model_eq_orientation'])
assert 'sorryAx' not in final.stdout.decode()
data = json.loads(audit.read_text())
data['axioms_fresh_import'] = final.stdout.decode()
data['status'] = 'accepted'
audit.write_text(json.dumps(data, indent=2)+'\n')
print(final.stdout.decode())
