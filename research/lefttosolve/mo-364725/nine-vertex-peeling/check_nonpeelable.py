"""Check nine-vertex apex completions above the complete closed cores through 24 tetrahedra."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "stellar-coarse"))
from classify_cores import boundary_matrix, determinant, echelon

TETRAHEDRA = [sum(1 << v for v in t) for t in combinations(range(9), 4)]


def check(tops):
    rows, matrix = boundary_matrix(tops)
    for prime in (2, 3):
        selections, _ = echelon(matrix, range(len(rows)), prime)
        if len(selections) < len(tops):
            return f"dependent_{prime}"
    rng = random.Random(0)
    for a in sorted(range(9), key=lambda a: sum(not (t >> a & 1) for t in tops)):
        off = [t for t in tops if not t >> a & 1]
        physical, entries = boundary_matrix(off)
        allowed = [i for i, r in enumerate(physical) if (r | (1 << a)) not in tops]
        for trial in range(4):
            chosen, _ = echelon(entries, allowed, 2)
            if len(chosen) < len(off):
                break
            if abs(determinant([entries[i] for i in chosen])) == 1:
                return "unit"
            rng.shuffle(allowed)
    raise ArithmeticError(("unresolved", tops))


def run(core_dir):
    for base_size, extra in [(23, 0), (24, 0), (23, 1)]:
        results = Counter()
        with (core_dir / f"cores{base_size}.jsonl").open() as records:
            for line in records:
                record = json.loads(line)
                original = record["top_simplices"]
                if "prime_divisor" in record:
                    results["excluded_ternary_core"] += 1
                    continue
                candidates = (t for t in TETRAHEDRA if t not in original)
                for more in combinations(candidates, extra):
                    results[check(original + list(more))] += 1
        print(json.dumps({"base":base_size, "extra":extra, "counts":dict(results)}))


if __name__ == "__main__":
    run(Path(sys.argv[1]))
