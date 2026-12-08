"""Recompute the two tight right capacities using the independent physical DPLL search."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="The sibling right-fibres/check.py")
    args = parser.parse_args()
    spec = spec_from_file_location("right_fibre_checker", args.checker)
    checker = module_from_spec(spec)
    spec.loader.exec_module(checker)
    rows = []
    for left, capacity, archived_right in [
        (31804531573431, 15, 28782241259776),
        (32608170874599, 14, 32483831709696),
    ]:
        assert left.bit_count() == 24
        excessive, rejection_nodes = checker.completions(left, capacity + 1)
        assert not excessive
        boards, enumeration_nodes = checker.completions(left, capacity)
        assert left | (archived_right << 45) in boards
        for board in boards:
            assert board & ((1 << 45) - 1) == left
            assert (board >> 45).bit_count() == capacity
            assert all(board & row != row for row in checker.PROGRESSIONS)
        payload = "".join(f"{board}\n" for board in boards).encode()
        rows.append(dict(left=left, capacity=capacity, distinct_attainers=len(boards),
                         first_board=boards[0], archived_right=archived_right,
                         rejection_nodes=rejection_nodes, enumeration_nodes=enumeration_nodes,
                         sorted_boards_sha256=sha256(payload).hexdigest()))
    print(json.dumps(rows, indent=2))

if __name__ == "__main__":
    main()
