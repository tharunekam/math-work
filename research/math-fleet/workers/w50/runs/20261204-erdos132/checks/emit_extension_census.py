"""Emit auditable Lean 4 kernel checks for the complete exported extension words."""
from collections import defaultdict
from pathlib import Path
import argparse

EXPECTED = {(11, 5): (31, 2), (11, 6): (575, 3), (12, 5): (15, 3),
            (12, 6): (440, 3), (13, 6): (50, 3)}

def emit(table, out):
    words = defaultdict(list)
    for row in table.read_text().splitlines():
        n, k, word = row.split("\t")
        n, k = int(n), int(k)
        if len(word) != n*(n-1)//2 or set(word) != set("012345"[:k]):
            raise ValueError("malformed edge trace")
        words[n,k].append(int(word[::-1], 8))
    if set(words) != EXPECTED.keys():
        raise ValueError("unexpected order or spectrum")
    for (n,k), (total, lower) in EXPECTED.items():
        group = words[n,k]
        assert len(set(group)) == len(group) == total
        stem = f"Extensions{n}C{k}"
        lines = ["import ExtensionCensusCore", "", "namespace Erdos132.ExtensionCensus." + stem,
                 "set_option maxRecDepth 12000", "set_option maxHeartbeats 4000000", ""]
        pages = []
        for i in range(0, len(group), 8):
            page = f"page{i//8:02d}"
            pages.append(page)
            entries = ",\n  ".join(map(str, group[i:i+8]))
            lines.extend([f"def {page} : List Nat := [", "  "+entries+"]",
                          f"theorem {page}_ok : {page}.all (checked {n} {k} {lower}) = true := by decide", ""])
        level = pages
        next_group = 0
        while len(level) > 1:
            parents = []
            for left, right in zip(level[::2], level[1::2]):
                name = f"group{next_group:02d}"
                next_group += 1
                lines.extend([f"def {name} : List Nat := {left} ++ {right}",
                              f"theorem {name}_ok : {name}.all (checked {n} {k} {lower}) = true :=",
                              f"  all_append_ok (xs := {left}) (ys := {right}) {left}_ok {right}_ok", ""])
                parents.append(name)
            if len(level) % 2:
                parents.append(level[-1])
            level = parents
        root = level[0]
        lines.extend([f"def catalogue : List Nat := {root}",
                      f"theorem verified (word : Nat) (member : word ∈ catalogue) : {lower} ≤ rareCount {n} {k} word := by",
                      f"  exact checked_sound (List.all_eq_true.mp {root}_ok word member)",
                      "", "end Erdos132.ExtensionCensus." + stem, "",
                      "#print axioms Erdos132.ExtensionCensus." + stem + ".verified", ""])
        (out / (stem+".lean")).write_text("\n".join(lines))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    emit(args.words,args.out)
