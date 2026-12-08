"""Check every one-point extension of the archived unbalanced 40-point boards."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

SIZE = 90
HALF = SIZE // 2
MASK = (1 << SIZE) - 1
COMMIT = "3021e378cac007878a45208550340837f48b77c9"
SOURCE_HASH = {
    21: "9e04e6608845ce4efc9f4f8b400d3709a539990b22b95bba719e8b86db4601f2",
    22: "c486f2f07dc21a4734cdcc8f3261d15e3e7974a1458224ff2740ce6805e97e1f",
    23: "8b8d9166500b5c870517ad2121aacb8e91e63b5acc521cd4ccd7584f6117f14f",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def archive_words(directory, left):
    """Parse precisely the named list chunks concatenated by the public definition."""
    data = (directory / f"Boards{left}.lean").read_bytes()
    require(sha256(data).hexdigest() == SOURCE_HASH[left], "unexpected archive bytes")
    source = data.decode("utf-8")
    chunks = {}
    pattern = rf"^private def (p{left}_\d+) : List Nat := \[([^\]]*)\]$"
    for name, body in re.findall(pattern, source, re.MULTILINE):
        require(name not in chunks, "duplicate chunk")
        chunks[name] = [int(item.strip()) for item in body.split(",")]
    [definition] = re.findall(rf"^def boards{left} : List Nat := (.+)$", source, re.MULTILINE)
    order = definition.split(" ++ ")
    require(len(order) == len(set(order)) and set(order) == set(chunks), "chunk order mismatch")
    return [word for name in order for word in chunks[name]]


def reflect(word):
    return sum(1 << (SIZE - 1 - p) for p in range(SIZE) if word & (1 << p))


def main(directory):
    manifest = json.loads((directory / "inventory.json").read_text())
    populations = {entry["left"]: entry for entry in manifest["per_population"]}
    progressions = [(a, d, tuple(a + k*d for k in range(4)))
                    for a in range(SIZE) for d in range(1, (SIZE - 1 - a)//3 + 1)]
    through = [[(a, d, points) for a, d, points in progressions if p in points]
               for p in range(SIZE)]
    seen = set()
    entries = []
    examples = []
    witnesses = sha256()
    histogram = Counter()
    for left in sorted(SOURCE_HASH):
        words = archive_words(directory, left)
        entry = populations[left]
        require(len(words) == entry["boards"] and len(set(words)) == len(words), "list count mismatch")
        digits = "".join(f"{word}\n" for word in sorted(words)).encode("ascii")
        require(sha256(digits).hexdigest() == entry["sorted_decimal_lines_sha256"], "list hash mismatch")
        checked = 0
        for original in sorted(words):
            reflected = reflect(original)
            require(reflect(reflected) == original and reflect(MASK ^ original) == MASK ^ reflected,
                    "reflection of board or its complement failed")
            for orientation, word, leading in (("direct", original, left), ("reflected", reflected, 40-left)):
                require(word not in seen and 0 <= word <= MASK, "repeated or oversized board")
                seen.add(word)
                occupied = {p for p in range(SIZE) if word & (1 << p)}
                require(len(occupied) == 40 and sum(p < HALF for p in occupied) == leading, "bad populations")
                require(all(not occupied.issuperset(points) for _, _, points in progressions), "board contains a 4-AP")
                for p in sorted(set(range(SIZE)) - occupied):
                    extended = occupied | {p}
                    hits = [(a, d) for a, d, points in through[p] if extended.issuperset(points)]
                    # An independent all-starts bit intersection counts the same progressions.
                    larger = word | (1 << p)
                    by_shift = sum((larger & (larger >> d) & (larger >> (2*d)) &
                                    (larger >> (3*d))).bit_count() for d in range(1, 30))
                    require(len(hits) == by_shift, "progression counters disagree")
                    checked += 1
                    histogram[len(hits)] += 1
                    if not hits:
                        examples.append([word, p])
                        continue
                    a, d = hits[0]
                    witnesses.update(f"{word} {p} {a} {d}\n".encode("ascii"))
        entries.append({"left": left, "right": 40-left, "direct_boards": len(words),
                        "boards_in_both_orientations": 2*len(words), "extensions_tested": checked})
    return {"source_commit": COMMIT, "source_sha256": {f"Boards{k}.lean": v for k,v in SOURCE_HASH.items()},
            "domain": "[0,90)", "data": entries, "distinct_boards": len(seen),
            "one_point_extensions": sum(histogram.values()), "four_ap_free_extensions": len(examples),
            "four_ap_free_examples": examples, "progressions_per_extension":
            {str(k): histogram[k] for k in sorted(histogram)},
            "least_blocking_progression_records_sha256": witnesses.hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    result = main(parser.parse_args().archive)
    print(json.dumps(result, indent=2))
