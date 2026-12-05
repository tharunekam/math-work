"""Compute exact edge multiplicities in every 11–13-site extension of the pinned ten-site cores."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys


def investigate(root, word_output=None):
    sys.path.insert(0, str(root))
    from fewdist import grow, load_patterns, load_solutions, place, rename

    patterns = load_patterns(root / "data/L10.json")
    solutions = load_solutions(root / "data/solutions.json", patterns)
    groups = defaultdict(dict)
    instances = Counter()
    embeddings = Counter()
    core_count = 0
    for core_id, variants in enumerate(solutions):
        for variant_id, sol in enumerate(variants):
            conf = place(sol.pattern, sol.lengths)
            core_count += len(sol.embeddings)
            candidates, extensions = grow(conf, 6 - len(conf.distances()))
            for subset in extensions:
                if not subset:
                    continue
                full = conf.with_points(candidates[j] for j in subset)
                squared = [full.d2(p, q) for p, q in combinations(full.points, 2)]
                word = tuple(rename(squared))
                counts = tuple(sorted(Counter(word).values()))
                n = len(full.points)
                group = (n, len(counts))
                if sum(counts) != n*(n-1)//2 or (n < 11 or n > 13):
                    raise ValueError("invalid extended edge partition")
                instances[group] += 1
                embeddings[group] += len(sol.embeddings)
                key = "".join(map(str, word))
                row = {"counts": counts, "word": key, "source": [core_id, variant_id, list(subset)]}
                prior = groups[group].setdefault(key, row)
                if prior["counts"] != counts:
                    raise ValueError("inconsistent count on a repeated word")
    if core_count != 282 or set(groups) != {(11,5),(11,6),(12,5),(12,6),(13,6)}:
        raise ValueError("unexpected core count or list of spectra")
    result = {"source_repository": "alonamit1729/planar-distance-sets",
              "source_commit": "2291ca086a40cbe91af37edcaaa608d5d0b4cab1",
              "cores_with_real_embeddings": core_count,
              "scope": "Exact edge multiplicities for every extension generated from the pinned core data. Completeness of the ten-site list and its geometric growth remain external to this calculation.",
              "spectra": []}
    for group, rows in sorted(groups.items()):
        n, sizes = group
        profiles = Counter(tuple(row["counts"]) for row in rows.values())
        classes = []
        for counts in sorted(profiles):
            rep = next(row for row in rows.values() if row["counts"] == counts)
            classes.append({"multiplicities": counts, "rare": sum(m <= n for m in counts),
                            "distinct_labelled_words": profiles[counts],
                            "representative_word": rep["word"], "source": rep["source"]})
        result["spectra"].append({"sites": n, "distances": sizes,
            "enumerated_extensions": instances[group],
            "extensions_counting_real_embeddings": embeddings[group],
            "distinct_labelled_words": len(rows),
            "minimum_rare": min(row["rare"] for row in classes),
            "profiles": classes})
    if word_output is not None:
        word_output.write_text("".join(f"{n}\t{k}\t{word}\n" for (n, k), words in sorted(groups.items()) for word in sorted(words)))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="seven-distances directory at the pinned revision")
    parser.add_argument("out", type=Path)
    parser.add_argument("words", type=Path, nargs="?")
    opt = parser.parse_args()
    data = investigate(opt.root.resolve(), opt.words)
    opt.out.write_text(json.dumps(data, indent=2) + "\n")
    for row in data["spectra"]:
        print(row["sites"], row["distances"], row["enumerated_extensions"],
              row["distinct_labelled_words"], len(row["profiles"]), row["minimum_rare"])
