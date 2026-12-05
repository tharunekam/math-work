"""Complete rooted planes subject to prescribed external STS(13) sections."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

ROWS = tuple(r for r in combinations(range(12), 3) if len({x // 2 for x in r}) == 3)
COL = {p: i for i, p in enumerate(p for p in combinations(range(12), 2) if p[0] // 2 != p[1] // 2)}
FOOT = {r: sum(1 << COL[p] for p in combinations(r, 2)) for r in ROWS}
BY_COL = tuple(tuple(r for r in ROWS if FOOT[r] & (1 << j)) for j in range(60))
ALL = (1 << 60) - 1


@lru_cache(maxsize=None)
def complete(required):
    """Return the twenty nonroot triples, or None if the exact cover is infeasible."""
    used = 0
    for r in required:
        if r not in FOOT or FOOT[r] & used:
            return None
        used |= FOOT[r]

    def search(left):
        if not left:
            return ()
        best = None
        pending = left
        while pending:
            bit = pending & -pending
            pending ^= bit
            choices = [r for r in BY_COL[bit.bit_length()-1] if FOOT[r] & left == FOOT[r]]
            if not choices:
                return None
            if best is None or len(choices) < len(best):
                best = choices
        for row in best:
            more = search(left ^ FOOT[row])
            if more is not None:
                return (row,) + more
        return None

    extra = search(ALL ^ used)
    return None if extra is None else required + extra


def pairs(rows):
    return Counter(p for r in rows for p in combinations(sorted(r), 2))


def point(d, s):
    return 2*d-1+s


def materialize(blocks, sections):
    """Directions are 1..66. A section chooses +d for bit 0 and -d for bit 1."""
    for b in blocks:
        if len(set(b)) != 6 or min(b) < 1 or max(b) > 66:
            raise ValueError("each block must have six distinct directions in 1..66")
    if max(pairs(blocks).values(), default=0) > 1:
        raise ValueError("two direction blocks repeat a pair")
    prescribed = [set() for b in blocks]
    declared = []
    for section in sections:
        signs = {abs(d): int(d < 0) for d in section}
        if len(section) != 13 or len(signs) != 13 or min(signs) < 1 or max(signs) > 66:
            raise ValueError("a signed section must choose points on thirteen distinct directions")
        secants = []
        for j, b in enumerate(blocks):
            hits = sorted(set(b) & signs.keys())
            if len(hits) not in (0,1,3):
                raise ValueError(f"invalid projection intersection with block {j+1}: {hits}")
            if len(hits) == 3:
                secants.append(hits)
                prescribed[j].add(tuple(sorted(2*b.index(d)+signs[d] for d in hits)))
        if pairs(secants) != Counter(combinations(sorted(signs), 2)):
            raise ValueError("projected secants must cover all 78 inner direction pairs exactly once")
        declared.append(tuple(sorted(point(d,s) for d,s in signs.items())))
    if len(set(declared)) != len(declared):
        raise ValueError("identical signed section supplied twice")
    planes = [(0,) + tuple(sorted(point(d,s) for d in b for s in (0,1))) for b in blocks]
    planes.extend(declared)
    lines = {(0,point(d,0),point(d,1)) for d in range(1,67)}
    for j, (b, required) in enumerate(zip(blocks,prescribed)):
        local = complete(tuple(sorted(required)))
        if local is None:
            raise ValueError(f"block {j+1} has no rooted STS(13) containing {sorted(required)}")
        lines.update(tuple(sorted(point(b[t//2],t%2) for t in r)) for r in local)
    incidences = pairs(lines)
    assert len(lines) == 66 + 20*len(blocks) and all(n == 1 for n in incidences.values())
    third = {}
    for row in lines:
        for a,b in combinations(row,2):
            third[a,b] = next(x for x in row if x not in (a,b))
    for plane in planes:
        for a,b in combinations(plane,2):
            assert third[a,b] in plane
    return sorted(lines), dict(root_blocks=len(blocks), external_planes=declared,
                               closed_planes=len(planes), lines=len(lines), covered_pairs=len(incidences),
                               missing_pairs=8778-len(incidences))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks",type=Path)
    parser.add_argument("sections",type=Path,help="JSON array of signed direction lists")
    parser.add_argument("--lines",type=Path)
    args=parser.parse_args()
    blocks=[tuple(sorted(map(int,s.split()))) for s in args.blocks.read_text().splitlines() if s.strip()]
    lines, report=materialize(blocks,json.loads(args.sections.read_text()))
    if args.lines:
        args.lines.write_text("".join(" ".join(map(str,l))+"\n" for l in lines))
    print(json.dumps(report,sort_keys=True))
if __name__=="__main__":
    main()
