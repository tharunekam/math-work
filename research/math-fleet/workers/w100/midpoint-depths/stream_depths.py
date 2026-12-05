"""Reproduce each closed exact depth theorem using the published rational coefficients."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

FIELDS = [('aSign', 3), ('cSign', 6), ('detSign', 9)]
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'

def case_source(modules, proofs, case, field, index):
    data = (modules / f'W100Data{case}.lean').read_text()
    header = data[:data.index(f'def weights{case} :')].replace('import W100IntervalCommon', 'import ExactDepth')
    published = data[data.index('def published :'):]
    def body(path):
        return '\n'.join(l for l in path.read_text().splitlines() if not l.startswith('import ')).strip()
    positive = body(modules / f'W100Proof{case}_verified_{index}.lean')
    negative = body(proofs / f'PathCase{case}_{field}.lean')
    conclusion = body(proofs / f'ExactCase{case}_{field}.lean')
    return header + published.strip() + '\n\n' + '\n'.join([positive, negative, conclusion, ''])

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lean', type=Path)
    ap.add_argument('modules', type=Path, help='Generated W100Data* and W100Proof*')
    ap.add_argument('proofs', type=Path, help='Generated PathCase* and ExactCase*')
    ap.add_argument('objects', type=Path, help='Compiled ExactDepth, DepthPath and W100IntervalCommon')
    ap.add_argument('--cases', nargs='+', type=int, choices=range(1, 10), default=range(1, 10))
    ap.add_argument('--fields', nargs='+', choices=[f for f, _ in FIELDS], default=[f for f, _ in FIELDS])
    ap.add_argument('--hashes-only', action='store_true')
    args = ap.parse_args()
    lean = args.lean.resolve()
    if not args.hashes_only and PIN not in subprocess.check_output([lean, '--version'], text=True):
        raise ValueError('Expected the pinned catalog Lean 4.33.1')
    for i in args.cases:
        for field, index in FIELDS:
            if field not in args.fields:
                continue
            source = case_source(args.modules, args.proofs, i, field, index)
            row = {'case': i, 'field': field, 'combined_source_sha256': hashlib.sha256(source.encode()).hexdigest()}
            if not args.hashes_only:
                env = dict(os.environ, LEAN_PATH=str(args.objects.resolve()))
                started = time.monotonic()
                p = subprocess.run([lean, '-j1', '--stdin'], input=source, env=env, capture_output=True, text=True)
                report = f"'SpectralAudit.Case{i}.{field}_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]"
                notes = ' '.join((p.stdout + p.stderr).split())
                if p.returncode or report not in notes or 'error:' in notes or 'sorryAx' in notes:
                    raise RuntimeError(f'{i} {field}: {p.returncode}, {notes}')
                row.update(code=p.returncode, seconds=round(time.monotonic()-started, 2), axioms=report, diagnostic=[])
            print(json.dumps(row), flush=True)

if __name__ == '__main__':
    main()
