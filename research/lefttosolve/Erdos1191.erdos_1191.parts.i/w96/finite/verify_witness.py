"""Independently check a dyadic Sidon witness using a bit for each occupied difference."""
import json
import sys
from pathlib import Path


def verify(packet):
    d, h, marks = (packet[k] for k in ("coefficient", "horizon", "marks"))
    assert type(d) is int and d > 0 and type(h) is int and h >= 0
    assert len(marks) == 2**h + 1
    assert all(type(v) is int and v >= 0 for v in marks)
    assert all(a < b for a, b in zip(marks, marks[1:]))
    seen = bytearray(marks[-1]//8 + 1)
    differences = 0
    for i, a in enumerate(marks):
        for b in marks[:i]:
            index, bit = divmod(a-b, 8)
            mask = 1 << bit
            assert not seen[index] & mask, (i, a, b, a-b)
            seen[index] |= mask
            differences += 1
    caps = [[k, marks[2**k], d*(k+1)*4**k] for k in range(h+1)]
    assert all(a <= b for _, a, b in caps)
    return {"coefficient": d, "horizon": h, "marks_count": len(marks),
            "distinct_positive_differences": differences, "dyadic_bounds": caps}


if __name__ == "__main__":
    print(json.dumps(verify(json.loads(Path(sys.argv[1]).read_text())), separators=(',', ':')))
