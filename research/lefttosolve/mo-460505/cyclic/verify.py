"""Produce and check 14-point triangle-hull witnesses for each enumerated cyclic plane."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


def verified_witness(labels, lines):
    table = {}
    for index, line in enumerate(lines):
        for shift in range(133):
            values = [(labels[i] + shift) % 133 for i in line]
            for j in range(3):
                pair = tuple(sorted((values[(j+1) % 3], values[(j+2) % 3])))
                point = values[j]
                if pair in table:
                    assert table[pair][0] == point
                else:
                    table[pair] = point, index, shift
    assert len(labels) == len(set(labels)) == 13 and all(0 <= x < 133 for x in labels)
    for start in ([0, 1, 2], [0, 1, 3]):
        known = list(start)
        instructions = []
        while len(known) < 14:
            for a, b in combinations(sorted(known), 2):
                if (a, b) in table and table[a, b][0] not in known:
                    value, index, shift = table[a, b]
                    assert a in known and b in known and a != b
                    assert sorted((a, b, value)) == sorted((labels[j]+shift) % 133 for j in lines[index])
                    known.append(value)
                    instructions.append([index, shift])
                    break
            else:
                break
        if len(known) == 14:
            return {"triangle": start, "introduced": known[3:], "line_and_shift": instructions}
    raise AssertionError("No hull witness for this enumeration result")


def build(work):
    output = []
    for typ in (1, 2):
        patterns = (work/f"patterns{typ}.txt").read_text().splitlines()
        lines = [list(map(int, s.split())) for s in patterns[:26]]
        index_pairs = [tuple(sorted(pair)) for line in lines for pair in combinations(line, 2)]
        assert len(set(index_pairs)) == len(index_pairs) == 78
        hits = []
        for line in (work/f"hits{typ}.txt").read_text().splitlines():
            tag, record, a, b, c, *points = line.split()
            assert tag == "HIT"
            labels = list(map(int, points))
            witness = verified_witness(labels, lines)
            hits.append({"pattern": int(record), "configurations": list(map(int, (a, b, c))),
                         "labels": labels, **witness})
        assert len(hits) == (8, 24)[typ-1]
        output.append({"system": typ, "abstract_lines": lines,
                       "patterns_sha256": sha256((work/f"patterns{typ}.txt").read_bytes()).hexdigest(),
                       "hits_sha256": sha256((work/f"hits{typ}.txt").read_bytes()).hexdigest(),
                       "witnesses": hits})
    return output


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(build(args.work_dir), separators=(",", ":"))+"\n")
