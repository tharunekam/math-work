"""Create a translated signed-line search domain using physical point certificates for one root sum."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('common', type=Path)
parser.add_argument('physical', type=Path)
parser.add_argument('output', type=Path)
args = parser.parse_args()
cert = json.loads(args.physical.read_bytes())
initial = [list(map(int,line.split())) for line in args.common.read_text().splitlines()]
assert len(initial) == 6 and all(a[0] == len(a)-1 for a in initial)
assert cert['sample'] == 323 and cert['plane'] == 1 and cert['dir'] == 1334
assert cert['base']['terminal'] is None
root = sorted(cert['base']['points'])
points = {r['point']:r['points'] for r in cert['records'] if r['terminal'] is None}
assert set(root).isdisjoint(points)
allowed = set(root) | points.keys()
assert allowed <= set(initial[0][1:] + initial[1][1:])
prior_arrows = set(zip(initial[4][1::2], initial[4][2::2]))
subset_arrows = {(x,y) for x,L in points.items() for y in L if y != x and y not in root}
arrows = sorted(prior_arrows|subset_arrows)
flat = [p for arrow in arrows for p in arrow]
for i,data in [(0,root),(1,sorted(points)),(4,flat)]: initial[i] = [len(data),*data]
args.output.write_text(''.join(' '.join(map(str,a))+'\n' for a in initial))
