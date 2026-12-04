"""Replay every reflected local proof and reject an invalid pivot."""
from hashlib import sha256
import json
from export import HERE
from local_trees import inc, footprints, make_tree

def canonical(mode, tile):
    r, c = divmod(tile//4,33)
    a, b = divmod(tile%4,2)
    if mode//2:
        r, a = 32-r, 1-a
    if mode%2:
        c, b = 32-c, 1-b
    return ((r*33+c)*2+a)*2+b

def point(mode, t):
    r,c = divmod(t,9)
    return 35*(34-r if mode//2 else r)+(34-c if mode%2 else c)

def replay(mode, target, rows, fuel):
    seen = set()
    def walk(index, occupied, depth):
        if not depth or not 0 <= index < len(rows):
            return False
        if index in seen:
            raise ValueError('constructor unexpectedly reuses an index')
        seen.add(index)
        start, q = divmod(rows[index],128)
        p = point(mode,q)
        if p not in target:
            return False
        choices = sorted((t for t in inc[p] if not occupied & footprints[t]),
                         key=lambda t: canonical(mode,t))
        return all(walk(start+j,occupied | footprints[t],depth-1)
                   for j,t in enumerate(choices))
    return walk(0,0,fuel) and len(seen) == len(rows)

masks = json.loads((HERE.parent/'packing-computation/local-hole-cuts.json').read_text())
solution = []
total = 0
for i, cells in enumerate(masks):
    rows, fuel = make_tree([35*r+c for r,c in cells])
    for mode in range(4):
        target = {point(mode,9*r+c) for r,c in cells}
        assert replay(mode,target,rows,fuel)
        invalid = next(j for j in range(81) if point(mode,j) not in target)
        assert not replay(mode,target,[invalid]+rows[1:],fuel)
        total += len(rows)
        solution.append([i,mode,len(rows),fuel])
receipt = dict(positive_checks=len(solution),damaged_pivot_rejections=len(solution),total_nodes_visited=total,trees=solution)
(HERE/'tree-replay.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt['positive_checks'],receipt['damaged_pivot_rejections'],total)
