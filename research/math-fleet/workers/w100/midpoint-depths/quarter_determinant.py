"""Replay the published interval-8 determinant in four independent kernel evaluations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
PREFIX = 'W100Depth8'
FIELDS = [('L', '0'), ('R', '(1/2)')]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('lean', 'modules', 'depths', 'objects', 'output'):
        ap.add_argument(key, type=Path)
    args = ap.parse_args()
    lean, modules, depths, objects, output = [getattr(args, k).resolve() for k in ('lean','modules','depths','objects','output')]
    output.mkdir(parents=True, exist_ok=True)
    if PIN not in subprocess.check_output([lean, '--version'], text=True):
        raise RuntimeError('Expected catalog Lean 4.33.1')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), str(objects)]))
    prelude = 'namespace SpectralAudit.Case8\nopen SpectralAudit.IntervalPolynomial\n'
    epilogue = 'end SpectralAudit.Case8\n'
    rows = []
    def compile_module(name, source):
        p = output/(name + '.lean')
        p.write_text(source)
        obj = output/(name + '.pending.olean')
        obj.unlink(missing_ok=True)
        start = time.monotonic()
        run = subprocess.run([lean, '-j1', '-o', obj.name, p.name], cwd=output,
                             env=env, text=True, capture_output=True)
        log = ' '.join((run.stdout + run.stderr).split())
        if run.returncode or 'error:' in log or 'sorryAx' in log or not obj.is_file():
            raise RuntimeError(f'{name}: {run.returncode} {log}')
        with obj.open('rb') as stream:
            if stream.read(5) != b'olean':
                raise RuntimeError(f'Incomplete Lean object {name}')
        obj.replace(output/(name + '.olean'))
        row = {'name': name, 'sha256': hashlib.sha256(source.encode()).hexdigest(),
               'seconds': round(time.monotonic()-start, 2), 'code': run.returncode,
               'log': log}
        rows.append(row)
        print(json.dumps(row), flush=True)
    previous = output/'W100Data8.olean'
    src = (modules/'W100Data8.lean').read_bytes()
    if (previous.is_file() and previous.stat().st_size > 10000 and
            (output/'W100Data8.lean').read_bytes() == src):
        probe = subprocess.run([lean, '-j1', '--stdin'], input='import W100Data8\n#check SpectralAudit.Case8.published\n', cwd=output,env=env,text=True,capture_output=True)
        if probe.returncode or 'SpectralAudit.Case8.published' not in probe.stdout:
            raise RuntimeError('Existing data object failed independent readback')
    else:
        compile_module('W100Data8', src.decode())
    common = 'import W100Data8\n' + prelude + (
        'theorem checked_children {n : Nat} {p : List Rat}\n'
        '    (left : check n (affine 0 (1/2) p) = true)\n'
        '    (right : check n (affine (1/2) (1/2) p) = true) : check (n+1) p = true := by\n'
        '  simp [check, left, right]\n') + epilogue
    compile_module(PREFIX+'Common', common)
    for first, a in FIELDS:
        for second, b in FIELDS:
            name = 'quarter'+first+second
            body = ('import '+PREFIX+'Common\n' + prelude +
                    'set_option maxRecDepth 120000 in\nset_option maxHeartbeats 100000000 in\n' +
                    f'theorem {name} : check 10 (affine {b} (1/2) (affine {a} (1/2) published.detSign.core)) = true := by\n'
                    '  decide +kernel\n' + epilogue)
            compile_module(PREFIX+first+second, body)
    imports = ''.join('import '+PREFIX+x+y+'\n' for x, _ in FIELDS for y, _ in FIELDS)
    result = imports + prelude + (
        'theorem verified_9 : check published.detSign.depth published.detSign.core = true :=\n'
        '  checked_children (checked_children quarterLL quarterLR) (checked_children quarterRL quarterRR)\n') + epilogue
    compile_module('W100Proof8_verified_9', result)
    for name in ('PathCase8_detSign', 'ExactCase8_detSign'):
        compile_module(name, (depths/(name+'.lean')).read_text())
    probe = subprocess.run([lean, '-j1', '--stdin'], cwd=output, env=env, text=True, capture_output=True,
                           input='import ExactCase8_detSign\n#print axioms SpectralAudit.Case8.detSign_valid_iff\n')
    actual = ' '.join((probe.stdout + probe.stderr).split())
    expect = "'SpectralAudit.Case8.detSign_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if probe.returncode or actual != expect:
        raise RuntimeError(f'Independent import: {probe.returncode}, {actual}')
    print(json.dumps({'code': 0, 'axioms': actual, 'reimport': True, 'modules':len(rows)}), flush=True)

if __name__ == '__main__':
    main()
