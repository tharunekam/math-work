"""Find physical complements of odd dilations of the primitive 104-square."""
import json
import runpy
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / "catalogue-with-208.py"))
area = base["squared_area"]
source = json.loads((HERE / "positive-square-208.json").read_text())

def board(scale):
    tiles = []
    for neg, x, y, w, h in source["normalizedPlacements"]:
        d, x, y = -neg * scale, x * scale, y * scale
        assert d >= 2 and sorted((w, h)) == [-neg, -2 * neg]
        if w > h:
            tiles.extend(((d-1,x,y,d-1,d), (d,x+d-1,y,d+1,d)))
        else:
            tiles.extend(((d-1,x,y,d,d-1), (d,x,y+d-1,d,d+1)))
    side = 104 * scale
    mask = sum(1 << (k-1) for k,x,y,w,h in tiles)
    assert len({r[0] for r in tiles}) == mask.bit_count() == 24
    assert all(sorted((w,h)) == [k,k+1] and 0 <= x <= side-w and
               0 <= y <= side-h for k,x,y,w,h in tiles)
    assert all(x+w <= X or X+W <= x or y+h <= Y or Y+H <= y
               for i,(_,x,y,w,h) in enumerate(tiles) for _,X,Y,W,H in tiles[i+1:])
    assert area(mask) == side*side
    return mask, sorted(tiles)

def main():
    masks, _ = base["corpus"].read_square_masks()
    results = {}
    for scale in (3,5):
        fixed, coords = board(scale)
        assert fixed.bit_length() == 30*scale
        eligible = {m for m in masks if m.bit_length() <= 160 and not m & fixed}
        by_side = {}
        for m in eligible:
            a = area(m)
            s = isqrt(a)
            assert s*s == a
            by_side.setdefault(s, []).append(m)
        pairs, full = [], []
        for n in range(30*scale,161):
            remaining = ((1<<n)-1) ^ fixed
            complete = base["exact_cover"](remaining, eligible)
            if complete is not None:
                full.append([n, [format(m,"x") for m in complete]])
            a = n*(n+1)*(n+2)//3 - (104*scale)**2
            for side, boards in sorted(by_side.items()):
                if side*side >= a: continue
                other = isqrt(a-side*side)
                if other%2 or other*other + side*side != a: continue
                for m in boards:
                    if m & ~remaining: continue
                    rest = remaining ^ m
                    if rest.bit_length()+1 <= other:
                        pairs.append([n, side, other, format(m,"x"), format(rest,"x")])
        results[scale] = dict(fixed=format(fixed,"x"), placements=coords,
                              already_in_census=fixed in masks, compatible=len(eligible),
                              complete_prefixes=full, two_fixed_squares=pairs)
    print(json.dumps(results,sort_keys=True))
if __name__ == "__main__":
    main()
