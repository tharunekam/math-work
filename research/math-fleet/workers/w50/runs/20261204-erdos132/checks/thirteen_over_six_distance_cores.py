"""Count all thirteen-site extensions of every six-distance ten-site core at budget seven."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

def run(root):
    sys.path.insert(0, str(root))
    from fewdist import grow, load_patterns, load_solutions, place
    patterns = load_patterns(root / "data/L10.json")
    solutions = load_solutions(root / "data/solutions.json", patterns)
    frequencies = defaultdict(Counter)
    witnesses = {}
    expanded = Counter()
    cores = 0
    for i, family in enumerate(solutions):
        for j, sol in enumerate(family):
            core = place(sol.pattern, sol.lengths)
            cores += len(sol.embeddings)
            points = core.points
            old = Counter(core.d2(p,q) for p,q in combinations(points,2))
            candidates, subsets = grow(core, 7-len(old))
            cross = [Counter(core.d2(x,p) for p in points) for x in candidates]
            mutual = {}
            for subset in subsets:
                if len(subset) != 3:
                    continue
                freq = old.copy()
                for t in subset:
                    freq.update(cross[t])
                for u,v in combinations(subset,2):
                    if (u,v) not in mutual:
                        mutual[u,v] = core.d2(candidates[u],candidates[v])
                    freq[mutual[u,v]] += 1
                profile = tuple(sorted(freq.values()))
                k = len(profile)
                if sum(profile)!=78 or k>7:
                    raise ValueError("invalid extension")
                frequencies[k][profile] += 1
                expanded[k] += len(sol.embeddings)
                if (k,profile) not in witnesses:
                    full = [*points, *(candidates[t] for t in subset)]
                    direct = Counter(core.d2(p,q) for p,q in combinations(full,2))
                    if direct != freq:
                        raise ValueError("direct all-pairs cross-check failed")
                    witnesses[k,profile] = [i,j,list(subset)]
    if cores != 282 or sum(frequencies[6].values())!=50:
        raise ValueError("independent six-colour overlap disagreed")
    result = {"source_commit":"2291ca086a40cbe91af37edcaaa608d5d0b4cab1",
              "cores_counting_real_embeddings":cores,
              "scope":"Thirteen-site configurations with at most seven distances that contain a ten-site six-distance core; geometric core completeness is external.",
              "groups":[]}
    for k,profiles in sorted(frequencies.items()):
        records = [{"multiplicities":list(profile),"rare":sum(v<=13 for v in profile),
                    "extensions":n, "example":witnesses[k,profile]} for profile,n in sorted(profiles.items())]
        result["groups"].append({"colours":k, "extensions":sum(profiles.values()),
            "extensions_counting_embeddings":expanded[k], "minimum_rare":min(r["rare"] for r in records),
            "distinct_profiles":len(records), "profiles":records})
    return result

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    data=run(args.root.resolve())
    args.output.write_text(json.dumps(data,indent=2)+"\n")
    for g in data["groups"]:
        print(g["colours"],g["extensions"],g["distinct_profiles"],g["minimum_rare"])
