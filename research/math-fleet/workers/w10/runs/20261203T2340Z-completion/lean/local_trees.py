"""Compact cell-pivot trees for the local corner clauses (no board-wide claim)."""
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
from export import HERE, table, tile_points, HEARTBEATS

footprints = []
inc = [[] for i in range(1225)]
for k in range(4356):
    points = [35*r+c for r,c in tile_points(k)]
    footprints.append(sum(1 << p for p in points))
    for p in points:
        inc[p].append(k)


def make_tree(target):
    frontier = deque([(target, 0, 1)])
    rows = []
    height = 0
    while frontier:
        remaining, used, depth = frontier.popleft()
        if not remaining:
            raise ValueError("The target admits an unrestricted disjoint tile cover")
        height = max(height, depth)
        best = None
        for p in remaining:
            choices = [k for k in inc[p] if not footprints[k] & used]
            if best is None or len(choices) < len(best):
                pivot, best = p, choices
            if len(best) <= 1:
                break
        first_child = len(rows)+len(frontier)+1 if best else 0
        for k in best:
            frontier.append(([p for p in remaining if not (footprints[k] >> p) & 1],
                             used | footprints[k], depth+1))
        r,c = divmod(pivot,35)
        rows.append(first_child*128+9*r+c)
    return rows, height


def files():
    masks = json.loads((HERE.parent/'packing-computation/local-hole-cuts.json').read_text())
    defs = []
    examples = []
    manifest = []
    total = 0
    for i, cells in enumerate(masks):
        rows, fuel = make_tree([35*r+c for r,c in cells])
        target = ','.join(str(9*r+c) for r,c in cells)
        defs.append(f'private def mask{i} : List Nat := [{target}]\n'+table(f'tree{i}', rows))
        for mode in range(4):
            examples.append(f'{HEARTBEATS}private theorem hit{i}m{mode} : localCheck {mode} (mask{i}.map (cornerPoint {mode})) tree{i} {fuel} 0 [] = true := by decide +kernel\n')
        manifest.append({'i':i,'fuel':fuel,'nodes':len(rows)})
        total += len(rows)
    return defs, examples, manifest


if __name__ == '__main__':
    defs, examples, manifest = files()
    begin = 'import LocalCuts\nnamespace Packing35.LocalTest\nopen Rup\n'
    end = '\nend Packing35.LocalTest\n'
    all_src = begin+'\n'.join(defs+examples)+end
    first = begin+defs[0]+'\n'+examples[0]+'\n'+examples[3]+end
    (HERE/'LocalControl.lean').write_text(first)
    # The large control contains corner constraints only.
    (HERE/'LocalAll.lean').write_text(all_src)
    (HERE/'local-size.json').write_text(json.dumps({
        'represented_cuts':len(examples),'distinct_trees':len(defs),'nodes':sum(p['nodes'] for p in manifest),
        'all_source_bytes':len(all_src.encode()),'first_control_bytes':len(first.encode()),'records':manifest,
        'sha256':sha256(all_src.encode()).hexdigest()},indent=2)+'\n')
