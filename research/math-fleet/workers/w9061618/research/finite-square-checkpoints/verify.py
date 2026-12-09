"""Verify the finite square-checkpoint Sidon witness by exact integer enumeration."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
data = json.loads((root / "witness.json").read_text())
values = data["members"]
assert values == sorted(set(values)) and values[0] >= 1
assert values[-1] <= data["cutoffs"][-1]
sums = bytearray(1 + (2 * values[-1]) // 8)
differences = bytearray(1 + values[-1] // 8)
sum_count = difference_count = 0

def mark(bits, number):
    byte, offset = divmod(number, 8)
    mask = 1 << offset
    if bits[byte] & mask:
        raise ValueError(f"Repeated integer {number}")
    bits[byte] |= mask

for j, largest in enumerate(values):
    mark(sums, largest + largest)
    sum_count += 1
    for i in range(j):
        smallest = values[i]
        mark(sums, smallest + largest)
        mark(differences, largest - smallest)
        sum_count += 1
        difference_count += 1

rows = []
for j, (cutoff, degree) in enumerate(zip(data["cutoffs"], data["degrees"]), 1):
    assert cutoff == 2 ** (j * j)
    count = sum(value <= cutoff for value in values)
    left = cutoff ** (degree - 2)
    right = count ** (2 * degree)
    assert left <= right
    rows.append(dict(j=j, cutoff=cutoff, count=count, degree=degree, lhs=str(left), rhs=str(right)))

result = dict(size=len(values), largest_member=values[-1], positive_differences_checked=difference_count,
              unordered_pair_sums_including_doubles=sum_count, duplicate_differences=0,
              duplicate_pair_sums=0, checkpoints=rows)
assert result == json.loads((root / "enumeration.json").read_text())
print(json.dumps(result, indent=2))
