"""Rebuild the complete physical prime-index argument from its pinned prerequisite builds."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

MODULES = [
    'Repeated41CatalogueCertificatesD20', 'Repeated41CatalogueRowsDataD20',
    'Repeated41CatalogueOrderD20', 'Repeated41CatalogueRowsD20',
    'Repeated41PhysicalEscapeD20', 'Repeated41PhysicalTwoPrimesD20',
    'Repeated41PhysicalPrimeCountD20',
]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sources', type=Path, help='directory containing the seven sources')
    parser.add_argument('residual', type=Path, help='output of the 22-module historical residual replay')
    parser.add_argument('catalogue', type=Path, help='stock-verified historical catalogue output')
    parser.add_argument('physical', type=Path, help='output of the five physical-roots source replays')
    parser.add_argument('order', type=Path, help='directory containing the generic prime-index order module')
    parser.add_argument('mathlib', type=Path, help='pinned Mathlib checkout used for the Lake environment')
    parser.add_argument('output', type=Path, help='fresh directory for compiled objects and receipts')
    args = parser.parse_args()
    edition = subprocess.check_output(['lean', '--version'], text=True).strip()
    mathrev = subprocess.check_output(['git', '-C', str(args.mathlib), 'rev-parse', 'HEAD'], text=True).strip()
    if LEAN not in edition or '4.33.1' not in edition or mathrev != MATHLIB:
        raise SystemExit('The requested Lean and Mathlib revisions are required.')
    if not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run in the pinned Mathlib Lake environment.')
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise SystemExit('Choose an empty output directory.')
    inputs = [p.resolve() for p in (args.residual, args.catalogue, args.physical, args.order)]
    environment = dict(os.environ, LEAN_NUM_THREADS='1', MALLOC_ARENA_MAX='1')
    inherited = [str(Path(v).resolve()) for v in environment['LEAN_PATH'].split(os.pathsep) if v]
    environment['LEAN_PATH'] = os.pathsep.join([str(output), *map(str, inputs), *inherited])
    receipt = {'lean': edition, 'mathlib': mathrev, 'commands': [], 'direct_inputs': {}, 'axioms': {}}
    for mod in MODULES:
        src = output / (mod + '.lean')
        shutil.copyfile(args.sources / src.name, src)
        text = src.read_text()
        for dep in re.findall(r'^import (\w+)\s*$', text, re.M):
            if dep in MODULES:
                continue
            obj = next((root / (dep + '.olean') for root in inputs if (root / (dep + '.olean')).is_file()), None)
            if obj is None:
                raise SystemExit(f'Missing direct project dependency {dep}')
            receipt['direct_inputs'][dep] = digest(obj)
        for stage, command in [
            ('compiler', ['lean', '--root=.', '-j1', '-M3000', '-DElab.async=false', '-DwarningAsError=true',
                          '-o', mod + '.olean', src.name]), ('kernel', ['leanchecker', '-v', mod])]:
            start = datetime.now(timezone.utc).isoformat()
            tick = time.monotonic()
            result = subprocess.run(command, cwd=output, env=environment, capture_output=True)
            log = result.stdout + result.stderr
            raw = log.decode()
            row = {'module': mod, 'stage': stage, 'argv': command, 'started_utc': start,
                   'seconds': round(time.monotonic()-tick, 3), 'exit': result.returncode,
                   'source_sha256': digest(src), 'log_sha256': sha256(log).hexdigest(), 'output': raw}
            receipt['commands'].append(row)
            if result.returncode:
                (output / 'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
                raise SystemExit(raw or f'{stage} exited {result.returncode}')
            if stage == 'compiler':
                row['object_sha256'] = digest(output / (mod + '.olean'))
                names = re.findall(r'^#print axioms (\S+)\s*$', text, re.M)
                reports = re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", raw, re.M)
                for name in names:
                    matches = [(n, ax) for n, _, ax in reports if n == name or n.endswith('.'+name)]
                    if len(matches) != 1:
                        raise SystemExit(f'Missing axiom audit for {name}')
                    whole, values = matches[0]
                    axioms = [item.strip() for item in values.split(',')] if values else []
                    if not set(axioms) <= ALLOWED:
                        raise SystemExit(f'Unexpected axioms for {whole}: {axioms}')
                    receipt['axioms'][whole] = axioms
            (output / 'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
            print(mod, stage, row['exit'], row['seconds'], flush=True)


if __name__ == '__main__':
    main()
