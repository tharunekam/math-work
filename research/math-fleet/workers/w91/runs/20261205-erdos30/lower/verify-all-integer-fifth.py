"""Verify h((m-1)^2-5) >= m for every integer 6 <= m <= 199."""
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json


def best_window(marks, count, modulus):
    """Return the length and start index of the shortest circular interval."""
    return min(
        (1 + (marks[(i + count - 1) % len(marks)] - marks[i]) % modulus, i)
        for i in range(len(marks))
    )


def verify():
    source = (Path(__file__).parent / "fifth-moment-results.json").read_bytes()
    fields = {
        row["q"]: [n - 1 for n in row["ruler"]]
        for row in json.loads(source)["fields"] if "ruler" in row
    }
    choices = {}
    for q, marks in fields.items():
        modulus = q * q - 1
        for m in range(7, q + 1):
            width, start = best_window(marks, m, modulus)
            row = (width, q, 1, start)
            if m not in choices or row < choices[m]:
                choices[m] = row

    # These four sizes need another dilation of a certified modular Bose ruler.
    extra = {20: (23, 7), 21: (23, 5), 140: (149, 19), 141: (149, 41)}
    for m, (q, multiplier) in extra.items():
        modulus = q * q - 1
        assert gcd(multiplier, modulus) == 1
        marks = sorted(n * multiplier % modulus for n in fields[q])
        width, start = best_window(marks, m, modulus)
        choices[m] = min(choices[m], (width, q, multiplier, start))

    witness_count = difference_count = 0
    index = []
    for m in range(6, 200):
        if m == 6:
            witness = [1, 2, 5, 11, 13, 18]
            record = {"m": m, "marks": witness}
        else:
            width, q, multiplier, start = choices[m]
            modulus = q * q - 1
            marks = sorted(n * multiplier % modulus for n in fields[q])
            witness = [
                1 + (marks[(start + j) % q] - marks[start]) % modulus
                for j in range(m)
            ]
            assert witness[-1] == width
            record = {"m": m, "q": q, "multiplier": multiplier,
                      "start_index": start, "width": width}
        assert len(witness) == m and witness == sorted(witness)
        assert witness[0] == 1 and witness[-1] <= (m - 1) ** 2 - 5
        differences = [b - a for a, b in combinations(witness, 2)]
        assert min(differences) > 0 and len(set(differences)) == m * (m - 1) // 2
        witness_count += 1
        difference_count += len(differences)
        index.append(record)
    return {"source_sha256": sha256(source).hexdigest(),
            "first": 6, "last": 199, "integer_witnesses": witness_count,
            "distinct_positive_differences": difference_count, "index": index}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
