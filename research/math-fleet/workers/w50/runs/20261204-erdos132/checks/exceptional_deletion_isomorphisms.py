"""Enumerate every isomorphism between deleted unresolved exceptional cores.

The search ranges over fixed target deletions and hue permutations. It does
not range over the 124,928 possible spoke codes or use the modular score.
"""

from collections import defaultdict
from itertools import permutations
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "certificates/eleven-core/exceptional-lean/ExceptionalSignatureData.lean"


def old_roots():
    for number, word_text in re.findall(r"def word(\d+) : Nat := (\d+)", DATA.read_text()):
        root, word = int(number), int(word_text)
        n = 6 if root < 5471 else 7
        matrix = [[-1] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                matrix[i][j] = matrix[j][i] = word & 7
                word >>= 3
        assert word == 0
        for middle in range(n):
            sites = tuple(i for i in range(n) if i != middle)
            yield root, middle, matrix, sites


def marks(matrix, sites, colours):
    return tuple(sum(8 ** colours[matrix[i][j]] for j in sites if i != j) for i in sites)


def assignments(options, chosen=()):
    if len(chosen) == len(options):
        yield chosen
        return
    for image in options[len(chosen)]:
        if image not in chosen:
            yield from assignments(options, chosen + (image,))


def main():
    deletions = list(old_roots())
    identity = tuple(range(4))
    sources = defaultdict(list)
    for root, middle, matrix, sites in deletions:
        old = marks(matrix, sites, identity)
        sources[tuple(sorted(old))].append((root, middle, matrix, sites, old))

    total_charts = compatible = candidates = exact_maps = 0
    examples = {}
    for target, missing, matrix, sites in deletions:
        for colours in permutations(identity):
            total_charts += 1
            painted_marks = marks(matrix, sites, colours)
            for root, middle, original, old_sites, old_marks in sources[tuple(sorted(painted_marks))]:
                compatible += 1
                options = [tuple(site for site,mark in zip(sites,painted_marks) if mark == old)
                           for old in old_marks]
                for matching in assignments(options):
                    candidates += 1
                    if any(original[old_sites[i]][old_sites[j]] != colours[matrix[matching[i]][matching[j]]]
                           for j in range(len(matching)) for i in range(j)):
                        continue
                    exact_maps += 1
                    code = sum(4 ** i * colours[matrix[site][missing]] for i, site in enumerate(matching))
                    key = root, middle, code
                    images = list(matching)
                    images.insert(middle, missing)
                    inverse = tuple(colours.index(c) for c in identity)
                    examples.setdefault(key, dict(root=root, middle=middle, code=code, target=target,
                                                  site=images, hue=inverse))

    score_rows = json.loads((ROOT / "receipts/eleven-exceptional-native/first-component-scan.json").read_text())
    score_hits = {(r["root"], middle, code) for r in score_rows["roots"] for middle,code in r["complete_score_matches"]}
    assert set(examples) <= score_hits
    collision = sorted(score_hits - set(examples))
    assert collision == [(5471, 0, 2730)]
    assert (len(deletions), total_charts, compatible, candidates, exact_maps, len(examples)) == (80,1920,910,6182,1196,125)
    result = dict(root_deletions=len(deletions), fixed_target_hue_charts=total_charts,
                  mark_compatible_triples=compatible, tested_site_permutations=candidates,
                  exact_site_and_hue_isomorphisms=exact_maps, distinct_spoke_codes=len(examples),
                  spurious_complete_score_hits=collision,
                  isomorphisms=[examples[key] for key in sorted(examples)])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
