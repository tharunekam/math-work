"""Check the H4382 row duals recovered from the independent suffix enumeration.

Run python3 verify_six_suffix_duals.py from any directory. The common checker
independently rebuilds ordered representation counts and all eligible points.
"""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from math import isqrt
from pathlib import Path
import sys

from verify_three_duals import check_case


def verified_bytes(path, expected):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == expected, path
    return data


def main():
    if sys.flags.optimize:
        raise RuntimeError("run without -O to enable all integer checks")
    search = Path(__file__).resolve().parent
    donor = json.loads(verified_bytes(search / "intermediate/horizon-4382.json",
        "db3db915742f778658770dbd13527932908fa90de2734c62a1fb78c179a7f447"))
    table = verified_bytes(search.parent / "receipts/six-maximal-survivors-numeric-order.tsv",
        "0285e1c3625aaa77fd5a45d92fe38354b1492354078a4983c11015fa20472326")
    proofs = json.loads(verified_bytes(search / "six-independent-row-duals.json",
        "a20aee347e65697d00bd135167f25a0ed0d008efd2d4380f1e276125f9c7d07d"))
    h, points = donor["horizon"], set(donor["elements"])
    assert h == 4382 and len(points) == len(donor["elements"]) == 346
    assert all(isinstance(x, int) and 0 <= x < h for x in points)

    low, high = {}, {}
    for n in range(64, h + 1):
        k = (n + 1).bit_length() - 1
        radius = isqrt(k - 1) + 1
        low[n], high[n] = 2 * (k - radius), 2 * (k + radius)
    expected = {}
    for line in table.splitlines():
        *key, size = map(int, line.split())
        assert key == sorted(set(key)) and len(key) == 6 and tuple(key) not in expected
        expected[tuple(key)] = size
    assert len(expected) == len(proofs) == 1530

    coordinates = terms = max_weight = 0
    for proof in proofs:
        with redirect_stdout(StringIO()):
            key = check_case(points, h, low, high, proof, expected_deletions=6)
        assert expected.pop(key) == proof["eligible"]
        coordinates += proof["eligible"]
        terms += len(proof["certificate"])
        max_weight = max(max_weight, *(row[2] for row in proof["certificate"]))
    assert not expected
    print(f"Verified {len(proofs)} unsplit integer contradictions.")
    print(f"{coordinates} eligible coefficients cancelled; {terms} positive terms; maximum weight {max_weight}.")


if __name__ == "__main__":
    main()
