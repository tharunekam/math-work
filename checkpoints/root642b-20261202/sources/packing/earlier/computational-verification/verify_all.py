import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile


def replay(stack):
    width = stack['n']
    top = [0] * width
    sides = set()
    for left, bottom, side in stack['placements']:
        if not (0 <= left and 1 <= side <= width and left + side <= width):
            raise ValueError(f'Out-of-strip square at width {width}')
        if side in sides or top[left:left + side] != [bottom] * side:
            raise ValueError(f'Duplicate or unsupported square at width {width}')
        top[left:left + side] = [bottom + side] * side
        sides.add(side)
    if min(top) != stack['height']:
        raise ValueError(f'Incorrect witness height at width {width}')


def main():
    parser = argparse.ArgumentParser(description='Verify all 61 OEIS A350417 entries')
    parser.add_argument('--workers', type=int, default=1)
    options = parser.parse_args()
    root = Path(__file__).resolve().parent
    stacks = json.loads((root / 'witnesses.json').read_text())
    if [s['n'] for s in stacks] != list(range(1, 62)):
        raise ValueError('Incomplete widths')
    for stack in stacks:
        replay(stack)
    expected = (root / 'exhaustive.log').read_text().splitlines()
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / 'verify')
        subprocess.run(['c++', '-std=c++20', '-O3', str(root / 'verify.cpp'), '-o', binary], check=True)
        def check(stack):
            width = stack['n']
            target = stack['height'] + 1
            row = subprocess.check_output([binary, str(width), str(target)], text=True).strip()
            if row != expected[width - 1] or ' EXHAUSTED ' not in row:
                raise ValueError(f'Upper check mismatch: {row}')
            return row
        with ThreadPoolExecutor(max_workers=options.workers) as pool:
            for result in pool.map(check, stacks):
                print(result, flush=True)
    print(f'All {len(stacks)} optimal heights verified.')


if __name__ == '__main__':
    main()
