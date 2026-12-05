import json
from pathlib import Path

record = json.loads(Path(__file__).with_name("zero-entry-congruence-mask.json").read_text())
modulus = 11

def canonical(matrix):
    positive = tuple(value % modulus for value in matrix)
    negative = tuple((-value) % modulus for value in positive)
    return min(positive, negative)

representatives = {}
for unit in range(1, modulus):
    inverse = pow(unit, -1, modulus)
    for variable in range(modulus):
        for matrix in (
            (unit, variable, 0, inverse), (unit, 0, variable, inverse),
            (0, unit, -inverse, variable), (variable, unit, -inverse, 0),
        ):
            representatives[canonical(matrix)] = tuple(v % modulus for v in matrix)

operations = record["operationsAtEleven"]
assert len(representatives) == 210 and len(operations) == 420
assigned = set()
for index, (a, b, c, d) in enumerate(representatives.values()):
    assert (a * d - b * c) % modulus == 1 and 0 in (a, b, c, d)
    choices = (
        (a, b, c, d), (b, -a, d, -c), (-c, -d, a, b),
        (a, a + b, c, c + d), (a, b - a, c, d - c),
        (a + c, b + d, c, d), (a - c, b - d, c, d),
    )
    for slot in (0, 1):
        target = canonical(choices[int(operations[2 * index + slot])])
        if target in assigned:
            raise ValueError("repeated target")
        assigned.add(target)
assert len(assigned) == 420
print("modulus 11: 210 sources, 420 distinct physical closed-neighbor targets")
