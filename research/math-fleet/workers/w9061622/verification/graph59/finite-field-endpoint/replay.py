"""Replay exactly the patched W103 module and its 23 immutable dependencies.

Run from a mathlib checkout at the revision in closure.json. Retrieve the
three cache roots with `lake exe cache get` and run this helper through
`lake env python3 replay.py EVIDENCE_CHECKOUT OUTPUT_DIRECTORY`.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'closure.json').read_bytes())
ROOTS = sorted({name for row in PINS['modules'].values() for name in row['imports'] if name.startswith('Mathlib.')})


def main(evidence, output):
    evidence = evidence.resolve()
    output = output.resolve()
    mathlib = Path.cwd()
    assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=mathlib, text=True).strip() == PINS['mathlib']
    assert (mathlib / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1'
    lean = subprocess.check_output(['lean', '--version'], text=True)
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
    output.mkdir(exist_ok=True, parents=True)
    build = output / 'build'
    build.mkdir(exist_ok=True)
    (output / 'lean-version.txt').write_text(lean)
    env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + os.environ.get('LEAN_PATH', ''))
    visited = {}

    def visit(name):
        if name in visited:
            return
        row = PINS['modules'][name]
        for dep in row['imports']:
            if dep in PINS['modules']:
                visit(dep)
        source = evidence / row['path']
        assert hashlib.sha256(source.read_bytes()).hexdigest() == row['source_sha256'], name
        patch = name == PINS['module']
        if patch:
            source = HERE / 'EndpointUpperMathlib.lean'
        local = build / (name + '.lean')
        shutil.copyfile(source, local)
        command = ['lean', '-j1', '-o', name + '.olean', name + '.lean']
        run = subprocess.run(command, cwd=build, env=env, capture_output=True)
        log = (run.stdout + run.stderr).decode()
        (output / (name + '.log')).write_text(log)
        axioms = {a.strip() for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in block.split(',') if a.strip()}
        clean = (run.returncode == 0 and axioms <= {'propext', 'Classical.choice', 'Quot.sound'} and not re.search(r"\bsorryAx\b|declaration uses 'sorry'|: error:", log))
        if patch:
            clean = clean and ("'" + PINS['decl'] + "' depends on axioms:") in log and ': warning:' not in log
        visited[name] = {'source_sha256':hashlib.sha256(local.read_bytes()).hexdigest(), 'command':command,
            'exit':run.returncode, 'axioms':sorted(axioms), 'passed':bool(clean)}
        (output / 'modules.json').write_text(json.dumps(visited, indent=2)+'\n')
        if not clean:
            raise RuntimeError(f'{name} failed: {log}')

    visit(PINS['module'])
    assert set(visited) == set(PINS['modules'])
    print(f"Verified {len(visited)} modules including {PINS['decl']}")


if __name__ == '__main__':
    if sys.argv[1:] == ['--cache-roots']:
        print('\n'.join(n.replace('.', '/') + '.lean' for n in ROOTS))
    else:
        main(Path(sys.argv[1]), Path(sys.argv[2]))
