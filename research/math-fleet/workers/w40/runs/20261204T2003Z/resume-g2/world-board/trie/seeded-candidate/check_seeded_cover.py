"""Kernel-check the exact 150 x 150 cover of the cached-seed W40 candidate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


CANDIDATE_SHA = '59bbe657bda53041c05f655b1762809fa28c2984659ca56e2369bb9fff67ea8d'
COMMON_SHA = '60a4fd262eb5ab31ccb774cb225661a5f5a436f2527021ee61af06a7ace24820'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def modules(candidate):
    start = candidate.index('namespace W40FullCover\n')
    cover = candidate[start:candidate.index('end W40FullCover', start)]
    join_start = cover.index('private theorem joinAll')
    numeric_start = cover.index('set_option maxRecDepth', join_start)
    numeric_end = cover.index('theorem gAll', numeric_start)
    blocks = re.findall(
        r'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\ndef [gf]\d+ :[^\n]+\n',
        cover[numeric_start:numeric_end],
    )
    if len(blocks) != 30:
        raise ValueError('Expected two numeric cover claims for each of 15 blocks')
    yield 'SeededCoverBase', 'import Common\n' + cover[:join_start] + 'end W40FullCover\n'
    for index in range(15):
        block = ''.join(blocks[2 * index:2 * index + 2])
        yield f'SeededCoverBlock{index}', (
            'import SeededCoverBase\nnamespace W40FullCover\n' + block + 'end W40FullCover\n')
    imports = ''.join(f'import SeededCoverBlock{i}\n' for i in range(15))
    proof = """end W40FullCover
namespace W40SeededCover
theorem fromChecks (passes : W40SeededCheck.Passed) :
    ∀ h : W40Coloring.Coloring, W40Reflection.Target h := W40FullCover.cover ⟨passes.1, W40SeededCheck.closed_eq.symm.trans passes.2⟩
end W40SeededCover
#print axioms W40SeededCover.fromChecks
"""
    yield 'SeededCover', (
        'import SeededCheck\n' + imports + 'namespace W40FullCover\n'
        + 'open W40Coloring W40Reflection W40PairData W40FullPairs\n'
        + cover[join_start:numeric_start] + cover[numeric_end:] + proof)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('candidate', type=Path, help='Expanded pinned 432,064-byte candidate')
    parser.add_argument('work', type=Path, help='Directory containing the checked Common and SeededCheck dependencies')
    parser.add_argument('--lean', default='lean')
    args = parser.parse_args()
    work = args.work.resolve()
    if digest(args.candidate) != CANDIDATE_SHA or digest(work / 'Common.olean') != COMMON_SHA:
        raise ValueError('Incorrect candidate or common proof dependency')
    lean_path = os.pathsep.join([str(work), os.environ.get('LEAN_PATH', '')]).rstrip(os.pathsep)
    reports = []
    for name, source in modules(args.candidate.read_text()):
        path = work / f'{name}.lean'
        path.write_text(source)
        command = [args.lean, '-j1', '-DElab.async=false', '-s', '131072', '-o', f'{name}.olean', path.name]
        start = time.monotonic()
        run = subprocess.run(command, cwd=work, env=dict(os.environ, LEAN_PATH=lean_path),
                             capture_output=True, text=True)
        receipt = {'module': name, 'command': command, 'elapsed_seconds': round(time.monotonic() - start, 3),
                   'exit_code': run.returncode, 'stdout': run.stdout, 'stderr': run.stderr,
                   'source_sha256': digest(path)}
        clean = run.returncode == 0 and not run.stderr and 'warning:' not in run.stdout
        if clean:
            receipt['olean_sha256'] = digest(work / f'{name}.olean')
        reports.append(receipt)
        (work / 'seeded-cover-shards.json').write_text(json.dumps(reports, indent=2) + '\n')
        if not clean:
            raise SystemExit(f'{name} failed; see seeded-cover-shards.json')


if __name__ == '__main__':
    main()
