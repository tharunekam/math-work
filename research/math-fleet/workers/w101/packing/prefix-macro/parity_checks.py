"""Check the four parity sums on full square tilings, partial placements and exact searches.

For a square of even side, the sums of (-1)^x and y*(-1)^(x+y) over all
its cells are zero. On a tile of odd width, even height 2q, and lower
corner (a,b), the contributions are 2q*(-1)^a and -q*(-1)^(a+b).
On a tile of even width both are zero. Adding and subtracting the two
resulting equalities separates the signed q sums for b even and b odd.
Transposition supplies the other two sums, separately for a even and a odd.

Each remaining tile must contribute its q to exactly one coordinate with
a sign. Consequently each signed projection of the four running sums must
be obtainable by signing the remaining q's. Opposite projections give
the same test. This is a necessary condition for completion.
"""

import argparse
import itertools
import json
from pathlib import Path
import random
import subprocess

from small_cell_check import compare

def score(rectangle):
    k,x,y,w,h = rectangle
    if w%2:
        return y%2, (1 if x%2 == 0 else -1)*(h//2)
    return 2+x%2, (1 if y%2 == 0 else -1)*(w//2)

def check_partial(layout, placed):
    sums = [0]*4
    pending = []
    for i,rect in enumerate(layout):
        bucket, value = score(rect)
        if i in placed: sums[bucket] += value
        else: pending.append(abs(value))
    total = sum(pending)
    assert sum(map(abs,sums)) <= total
    bits = 1
    for weight in pending: bits |= bits << weight
    for a,b,c in itertools.product([-1,1], repeat=3):
        projected = a*sums[0]+b*sums[1]+c*sums[2]+sums[3]
        assert (total+projected) % 2 == 0
        assert (bits >> ((total+projected)//2)) & 1
    
def validate(side,layout):
    assert side%2==0
    seen = set()
    for k,x,y,w,h in layout:
        assert sorted((w,h)) == [k,k+1]
        assert 0<=x<=side-w and 0<=y<=side-h
        for i,j in itertools.product(range(x,x+w),range(y,y+h)):
            assert (i,j) not in seen
            seen.add((i,j))
    assert len(seen)==side*side

def audit(layouts):
    rng = random.Random(314229)
    partials = 0
    for side,layout in layouts:
        validate(side,layout)
        size=len(layout)
        check_partial(layout, set(range(size)))
        if size<=9:
            masks=range(1<<size)
        else:
            masks=[rng.getrandbits(size) for _ in range(10000)]
        for mask in masks:
            check_partial(layout,{i for i in range(size) if mask>>i & 1})
            partials+=1
    return partials

def run(solver, boards, budget):
    rows = []
    for i,(side,shapes) in enumerate(boards):
        flat = [v for row in shapes for v in row]
        rows.append(" ".join(map(str,[i,side,budget,len(shapes),*flat])))
    proc = subprocess.run(solver, input="\n".join(rows), text=True, check=True,
                          capture_output=True)
    out = [list(map(int, line.split())) for line in proc.stdout.splitlines()]
    return {row[0]:row[1:] for row in out}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("solver", type=Path)
    parser.add_argument("--before", type=Path, help="Optional original executable for an identical-node-order comparison")
    args = parser.parse_args()
    root = Path(__file__).parent
    filtered = [str(args.solver.resolve()),"--parity"]
    print("Small exact cell reference",compare(filtered,run))
    labels = [2,3,4,5,6,7,9]
    first = run(filtered,[(16,[(k,k+1,k) for k in labels])],100000)[0]
    assert first[0] == 1
    atlas = json.loads((root.parent/"n51-diagonal"/"fixed-region-complete.json").read_text())
    layouts = [(16,[first[i:i+5] for i in range(2,len(first),5)])]
    layouts += [(atlas["board"],record["placements"]) for record in atlas["witnesses"]]
    print("Full layouts and partial assignments",len(layouts),audit(layouts))
    if args.before:
        results = json.loads((root/"labels-32-52.json").read_text())
        boards = [(side,[(i+32,i+33,i+32) for i in range(21) if mask>>i&1])
                  for side,mask in results["first_result"]["unresolved"][:12]]
        before = run([str(args.before.resolve())],boards,300000)
        after = run(filtered,boards,300000)
        assert len(before) == len(after) == len(boards)
        assert all(before[i][0] == after[i][0] == 0 for i in range(len(boards)))
        print("Twelve exhausted inventories, original and parity-filtered visits",
              sum(r[1] for r in before.values()),sum(r[1] for r in after.values()))

if __name__ == "__main__":
    main()
