"""Independent finite arithmetic check of the A373611 reflection claims."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import json


def polygonal(index):
    return index * max(7 * index - 5, 0) // 2


def main():
    counts = Counter()
    minimum_slack = None
    equality_case = None
    for modulus in range(1, 2049):
        residue = modulus % 7
        if residue not in (1, 2, 4):
            continue
        multiplier = {1: 1, 2: 4, 4: 2}[residue]
        center, remainder = divmod(5 + 2 * modulus * multiplier, 7)
        assert remainder == 0 and 0 <= center < 2 * modulus
        for original in range(2 * modulus):
            index = min(original, (center - original) % (2 * modulus))
            value = polygonal(index)
            assert 0 <= index < 2 * modulus
            assert 14 * index <= 22 * modulus + 5
            assert (value - polygonal(original)) % modulus == 0
            assert 56 * value + 25 == (14 * index - 5) ** 2
            assert 14 * value + 7 <= 121 * modulus ** 2
            slack = 121 * modulus ** 2 + 6 - 14 * value - 77 * modulus
            assert slack >= 0
            if minimum_slack is None or slack < minimum_slack:
                minimum_slack = slack
                equality_case = [modulus, original, index, value]
            counts[residue] += 1
    print(json.dumps({
        "m_range_inclusive": [1, 2048],
        "input_index_range": "0 <= k < 2*m",
        "counts_by_modulo_7": counts,
        "total_eligible_pairs": sum(counts.values()),
        "residue_specific_strengthening_minimum_slack": minimum_slack,
        "witness_m_k_l_P": equality_case,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest()
    }, indent=2))


if __name__ == "__main__":
    main()
