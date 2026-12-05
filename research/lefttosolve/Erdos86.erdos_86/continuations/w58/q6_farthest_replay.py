"""Independently check all marked distance-25 witnesses against all labelled maxima."""
import argparse
from collections import Counter
from pathlib import Path

from check_q6_orbit_catalog import generators, lines, masks_for_statistics, orbit, statistics


def main():
    base = Path(__file__).parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edits", type=Path, nargs="?", default=base / "q6_edit_results.txt")
    parser.add_argument("classes", type=Path, nargs="?", default=base / "q6_132_classes.txt")
    args = parser.parse_args()
    inputs = [(int(fields[0], 16), int(fields[2], 16)) for _, fields in
              lines(args.edits.read_bytes()) if int(fields[1]) == 25]
    assert len(inputs) == 4 and len({g for g, _ in inputs}) == 4
    actions, incidence = generators(), masks_for_statistics()
    best = [193] * len(inputs)
    near = [set() for _ in inputs]
    sizes = Counter()
    for line, fields in lines(args.classes.read_bytes()):
        candidates = orbit(int(fields[0],16), actions)
        assert len(candidates) == int(fields[1])
        sizes[line] = len(candidates)
        for i, (start, _) in enumerate(inputs):
            for candidate in candidates:
                delta = (start ^ candidate).bit_count()
                if delta < best[i]:
                    best[i] = delta
                    near[i] = {candidate}
                elif delta == best[i]:
                    near[i].add(candidate)
    assert sum(sizes.values()) == 3375360
    print("distinct labelled maxima compared per starting graph", sum(sizes.values()))
    for i, (start, chosen) in enumerate(inputs):
        assert start.bit_count() == 131
        assert best[i] == 25 and near[i] == {chosen}
        print(f"start {start:048x} distance {best[i]} nearest {len(near[i])}")
        hist = statistics(start, incidence)[0]
        assert tuple(hist) == (1,19,24,196,0)
        print("  faces with 0 through 4 present edges", *hist)
        canonical_near = min(near[i])
        print(f"  least nearest mask {canonical_near:048x} removed",
              (start & ~canonical_near).bit_count(), "added", (canonical_near & ~start).bit_count())
    starts = {g for g, _ in inputs}
    classified = 0
    while starts:
        rep = min(starts)
        images = orbit(rep, actions)
        assert len(images) == 46080
        print(f"start class smallest marked mask {rep:048x} orbit {len(images)}",
              "represented by", len(starts & images), "marked masks")
        starts.difference_update(images)
        classified += 1
    assert classified == 1
    print("distinct starting isomorphism classes", classified)


if __name__ == "__main__":
    main()
