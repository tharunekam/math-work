"""Five-row single-loose-hole transfer for a single NW triple on an even ten-hole board."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from odd_diagonal import goal, oriented, normalize, signature, subtract
from shallow_frontiers import Strip


def turn(points):
    return tuple(sorted((y,x) for x,y in points))


class Series:
    def __init__(self, strip, points, minimum):
        state = strip.prefix(points, minimum)
        self.minimum, self.states = minimum, []
        seen = {}
        width = minimum
        while True:
            key = (width%6, frozenset(state))
            if key in seen:
                self.start = seen[key]
                assert width - self.start == 6
                return
            seen[key] = width
            self.states.append(state)
            state = strip.next(state, 0)
            width += 1

    def at(self, width):
        idx = width if width < self.start else self.start+(width-self.start)%6
        return self.states[idx-self.minimum]


def main():
    nine = Path(__file__).resolve().parents[1] / "nine"
    triples = json.loads((nine / "triple-classification.json").read_text())["triples"]
    pairs = json.loads((nine / "corner-classification.json").read_text())["fifteen_feasible_pairs"]
    strip = Strip(5)
    def short(points):
        return tuple(sorted((x,y) for x,y in points if y<5))
    starts = {short(q) for t in triples+pairs for q in (t,turn(t))}
    left = {q: Series(strip,q,15) for q in starts}
    right = [Series(strip,q,13) for q in pairs]
    latest_left = max(q.start for q in left.values())
    latest_right = max(q.start for q in right)
    # At n >= L+R+8, an inserted hole in a length-(n+6) strip can move six
    # places left if x>=L+6, or stay put while its right half shortens by six.
    assert (latest_left, latest_right) == (26,13)
    assert 50 >= latest_left+latest_right+8
    @lru_cache(None)
    def edge(n, points, far):
        lhs, rhs = left[points], right[far]
        clean = strip.join(lhs.at(n-15), rhs.at(13))
        holes = set()
        for x in range(15,n-15):
            for y in range(5):
                if (x%6,y) not in holes and strip.join(
                    strip.next(lhs.at(x),1<<y),rhs.at(n-x-3)):
                    holes.add((x%6,y))
        return clean, holes
    reports = []
    for n in (50,60,70):
        hits = defaultdict(list)
        for cell in product(range(6),repeat=2):
            hits[normalize(signature([cell]))].append(cell)
        found = []
        before = 0
        for i,triple in enumerate(triples):
            for ne,sw,se in product(range(4),repeat=3):
                fixed = triple + oriented(n,1,pairs[ne])+oriented(n,2,pairs[sw])+oriented(n,3,pairs[se])
                valid = hits[normalize(subtract(goal(n),signature(fixed)))]
                if not valid:
                    continue
                before += len(valid)
                edges = (edge(n,short(turn(triple)),ne^1), edge(n,short(triple),sw),
                         edge(n,short(turn(pairs[sw])),se^1), edge(n,short(pairs[ne]),se))
                dirty = [j for j,(clean,_) in enumerate(edges) if not clean]
                if len(dirty)>1:
                    continue
                for r,c in valid:
                    positions = ((c,r),(r,c),(c,(n-1-r)%6),(r,(n-1-c)%6))
                    locations = [4] if not dirty else []
                    for j,(_,allowed) in enumerate(edges):
                        if (not dirty or j==dirty[0]) and positions[j] in allowed:
                            locations.append(j)
                    if locations:
                        found.append([i,ne,sw,se,r,c,locations])
        print(n, before, len(found))
        reports.append({"representative":n,"after_signature":before,"profiles":found})
    assert [len(row["profiles"]) for row in reports] == [0,296,0]
    print(json.dumps(reports,separators=(",",":")))


if __name__ == "__main__":
    main()
