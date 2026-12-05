"""Canonical marked primitive profiles attaining the exact eventual size offset."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import runpy
import sys

canonical = runpy.run_path(str(Path(__file__).with_name("ClassifyCoordinates.py")))["canonical"]


def minima(paths):
    profiles = defaultdict(Counter)
    for path in paths:
        with open(path, encoding="utf-8") as records:
            for line in records:
                if not line.startswith("unit "):
                    continue
                old, link, _ = line.split("|")
                facets = list(map(int, old.split()[1:]))
                lifted = list(map(int, link.split()))
                d = facets[0].bit_count()
                offset = len(facets) + len(lifted) - 9*d
                profiles[d, offset][canonical(facets, lifted)] += 1
    low = min(offset for _, offset in profiles)
    return {"least_offset": low,
            "all_counts": {f"{d},{offset}": len(classes)
                           for (d, offset), classes in sorted(profiles.items())},
            "minimal_marked_types": [
                {"rank": d, "facets": pair[0], "link": pair[1], "multiplicity": multiplicity}
                for (d, offset), group in sorted(profiles.items()) if offset == low
                for pair, multiplicity in sorted(group.items())]}


if __name__ == "__main__":
    print(json.dumps(minima(sys.argv[1:]), indent=2))
