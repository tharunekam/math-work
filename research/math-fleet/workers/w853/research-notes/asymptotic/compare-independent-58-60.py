"""Compare the two 58–60 receipts and independently verify the interval handoffs."""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


def read(path):
    return json.loads(Path(path).read_bytes(), parse_float=Fraction)


def audit(first, second):
    first_bytes = Path(first).read_bytes()
    assert first_bytes == Path(second).read_bytes(), "separate verifier outputs differ"
    a = read(first)
    assert a["orders"] == [58, 59, 60]
    assert a["rangeKernels"]["raw"] == [470, 492, 662, 826]
    assert [a["rangeKernels"]["schur"][key] for key in ("first", "last")] == [58, 60]
    assert [p["n"] for p in a["rangeKernels"]["profiles"]] == a["orders"]
    assert len(a["result"]) == 3
    largest_natural = Fraction(str(a["capacity"]["naturalBound"]))
    endpoints = {}
    for n, row, norm in zip(a["orders"], a["result"], a["calibration"]["normalized"]):
        assert n == row["n"] == norm[0]
        natural = Fraction(int(norm[2]), 10**12)
        assert natural == Fraction(int(row["normalizedNaturalUpper"]),10**12) < largest_natural
        small = row["small"]
        assert [(v[0],v[1]) for v in small] == [(n,l) for l in range(2,77,2)]
        assert row["smallUnit"] == 10**6 and row["smallMinimumSlack"] == min(v[2] for v in small) > 0
        for _, l, _, (qlo, qhi, vlo, vhi) in small:
            assert qlo*n*n <= l*10**5 <= qhi*n*n and 0 <= vlo < vhi
        cells = row["direct"]["proven"]
        assert row["direct"]["unit"] == row["directUnit"] == 10**7
        assert row["directMinimum"] == min(c["lower"] for c in cells)
        assert Fraction(row["directMinimum"], row["directUnit"]) > natural
        cursor = 78
        for c in cells:
            assert c["n"] == n and c["L"] == cursor
            assert c["K"] >= cursor and c["K"] % 2 == 0
            cursor = c["K"] + 2
        assert (row["direct"]["low"],row["direct"]["high"]) == (78,cursor-2)
        threshold = 49 if n == 58 else 54
        assert cursor*1000 >= threshold*n*n
        endpoints[str(n)] = [row["smallMinimumSlack"], len(cells), cursor-2, row["directMinimum"]]
    for key,left,right in [("order58Extra",49,54),("reflection",54,126)]:
        sheet = a[key]
        assert [Fraction(v)*1000 for v in sheet["interval"]] == [left,right]
        cursor = left
        for row in sheet["shelves"]:
            assert row["lo"] == cursor < row["cap"]
            cursor = row["cap"]
            assert row["adjustedLower"] > largest_natural
        assert cursor == right
    assert Fraction(a["capacity"]["staticFrom"]) == Fraction(126,1000)
    def truncated_exponential(t):
        assert t >= 0
        term = total = Fraction(1)
        for k in range(1,11):
            term *= t / k
            total += term
        return total
    assert truncated_exponential(Fraction(460,1000)*(Fraction(5,8)**2-Fraction(1,256))) > largest_natural
    cursor = 460
    for shelf in a["capacity"]["shelves"]:
        if shelf["lo"] < 126:
            continue
        assert shelf["cap"] == cursor > shelf["lo"]
        cursor = shelf["lo"]
        coefficient = Fraction(shelf["weightedCoefficientFloor"])
        assert truncated_exponential(Fraction(cursor,1000)*(coefficient-Fraction(1,256))) > largest_natural
    assert cursor == 126
    h = hashlib.sha256(first_bytes).hexdigest()
    return {"bytes":len(first_bytes),"sha256":h,"orders":endpoints,"exactIntegerAndRationalHandoffs":True}


if __name__ == "__main__":
    print(json.dumps(audit(*sys.argv[1:]),separators=(",",":")))
