"""Replay the finite h=3 certificates, with explicit failure on incomplete searches."""
from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse
import json
from verify_height3 import check_dual

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--skip-search', action='store_true', help='only check the bin duals and exact budget')
    args = parser.parse_args()
    searches = json.loads((ROOT / 'height3_search_rows.json').read_text())
    duals = json.loads((ROOT / 'height3_dual_rows.json').read_text())
    assert [row[0] for row in searches] == list(range(7, 19)), 'incomplete finite search table'
    assert [row[0] for row in duals] == list(range(19, 47)), 'incomplete finite dual table'
    if not args.skip_search:
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / 'height3_positions'
            run(['g++', '-std=c++20', '-O3', '-march=native', str(ROOT / 'height3_positions.cpp'), '-o', str(exe)], check=True)
            for stage, width, nodes in searches:
                proc = run([str(exe), str(stage), str(width), '3', str(nodes + 1), '1'], text=True, capture_output=True, check=True)
                result = dict(token.split('=') for token in proc.stdout.split())
                assert result['feasible'] == '0' and int(result['nodes']) == nodes, (stage, proc.stdout)
                print(f'Exhausted stage {stage} at width {width} in {nodes} nodes', flush=True)
    search_cost = sum((Fraction(width + 2, 1 << stage) for stage, width, _ in searches), Fraction())
    dual_cost = sum(map(check_dual, duals), Fraction())
    first = 47
    tail_cost = Fraction(8192 * (first * first + 2 * first + 3) + 2, 1 << (first - 1))
    total = search_cost + dual_cost + tail_cost
    assert total == Fraction(16972601263143, 35184372088832) and total < Fraction(1, 2)
    print(f'Search cost {search_cost}, bin-dual cost {dual_cost}, quadratic-tail cost {tail_cost}, total {total}')


if __name__ == '__main__':
    main()
