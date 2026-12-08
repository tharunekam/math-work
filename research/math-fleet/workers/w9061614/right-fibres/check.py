"""Check all right-half completions of the left masks in the archived catalogue."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import sys

WIDTH = 45
MASK = (1 << WIDTH) - 1
PROGRESSIONS = [
    sum(1 << (start + index * step) for index in range(4))
    for step in range(1, 30)
    for start in range(90 - 3 * step)
]


def bits(word):
    while word:
        bit = word & -word
        yield bit
        word ^= bit


def completions(left, right_size):
    forbidden = set()
    for progression in PROGRESSIONS:
        left_terms = progression & MASK
        if left_terms & ~left == 0:
            right_terms = progression >> WIDTH
            if not right_terms:
                raise ValueError("The chosen left half contains a progression.")
            forbidden.add(right_terms)

    solutions = []
    nodes = 0

    def search(picked, available, edges):
        nonlocal nodes
        nodes += 1
        forced_out = 0
        for edge in edges:
            if edge & (edge - 1) == 0:
                forced_out |= edge
        if forced_out:
            available &= ~forced_out
            edges = [edge for edge in edges if not edge & forced_out]
        slack = picked.bit_count() + available.bit_count() - right_size
        if slack < 0:
            return

        # Each disjoint forbidden set requires its own unselected site.
        used = 0
        weights = [0] * WIDTH
        for edge in edges:
            if not edge & used:
                used |= edge
                slack -= 1
                if slack < 0:
                    return
            weight = 1 << (4 - edge.bit_count())
            for bit in bits(edge):
                weights[bit.bit_length() - 1] += weight

        if not edges:
            needed = right_size - picked.bit_count()
            for extra in combinations(bits(available), needed):
                solutions.append(left | ((picked | sum(extra)) << WIDTH))
            return

        pivot = 1 << max(range(WIDTH), key=weights.__getitem__)
        remaining = available ^ pivot
        search(picked, remaining, [edge for edge in edges if not edge & pivot])
        if picked.bit_count() < right_size:
            reduced = {edge & ~pivot for edge in edges}
            search(picked | pivot, remaining, sorted(reduced, key=lambda e: (e.bit_count(), e)))

    search(0, MASK, sorted(forbidden, key=lambda e: (e.bit_count(), e)))
    return sorted(solutions), nodes


def read_boards(source):
    groups = re.findall(r'private def p\d+_\d+ : List Nat := \[([^\]]*)\]', source)
    return [int(word) for group in groups for word in re.findall(r'\d+', group)]


def audit(directory):
    summary = {}
    for population, expected_count in [(21, 890), (22, 247), (23, 17)]:
        path = directory / f"Boards{population}.lean"
        source = path.read_bytes()
        boards = read_boards(source.decode())
        assert len(boards) == len(set(boards)) == expected_count
        by_left = defaultdict(list)
        for board in boards:
            left = board & MASK
            assert board < 1 << 90 and left.bit_count() == population and board.bit_count() == 40
            by_left[left].append(board)
        total_nodes = 0
        digest = sha256()
        histogram = Counter()
        for left, expected in sorted(by_left.items()):
            actual, nodes = completions(left, 40 - population)
            if actual != sorted(expected):
                raise ValueError(f"Catalogue mismatch at left mask {left}.")
            total_nodes += nodes
            histogram[len(actual)] += 1
            for word in actual:
                digest.update(word.to_bytes(12, "little"))

        summary[str(population)] = {
            "source_sha256": sha256(source).hexdigest(),
            "left_masks": len(by_left),
            "boards": len(boards),
            "search_nodes": total_nodes,
            "fibres_by_number_of_completions": dict(sorted(histogram.items())),
            "ordered_board_sha256": digest.hexdigest(),
        }
    return summary


if __name__ == "__main__":
    print(json.dumps(audit(Path(sys.argv[1])), indent=2) + "\n", end="")
