"""Check the exact shifted Pascal envelope and every interior boundary transition."""
from hashlib import sha256
from math import comb
import json


def verify(dimension=128, base_max=32):
    specimen = sha256()
    entries = 0
    for n in range(base_max + 1):
        previous = []
        for a in range(dimension + 1):
            row = []
            for b in range(dimension + 1):
                from_pascal = comb(n + a, a) if b == 0 else comb(n + b, b) if a == 0 else previous[b] + row[b-1]
                exact = comb(n + a + b, a) + comb(n + a + b, b) - comb(a + b, a)
                if from_pascal != exact:
                    raise ValueError((n, a, b, exact, from_pascal))
                row.append(exact)
                specimen.update(f"{n},{a},{b},{exact}\n".encode())
                entries += 1
            previous = row
    return {"base_parameter": [0, base_max], "two_offsets": [0, dimension],
            "entries": entries, "ordered_integer_rows_sha256": specimen.hexdigest()}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
