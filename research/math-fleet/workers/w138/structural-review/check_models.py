"""Check 20 concrete geometric countermodels to two tempting simplifications."""
import itertools
import json
from pathlib import Path

PINS = ((6,7,8,1), (7,8,9,0), (6,7,9,0), (6,8,9,0),
        (4,5,6,0), (7,10,11,0), (5,7,9,0))

def check(row):
    omitted = set(row["omitted"])
    vertices = [v for v in range(16) if v not in omitted]
    triples = list(itertools.combinations(vertices, 3))
    length = row["orientation_length"]
    bits = format(int(row["orientation_hex"], 16), f"0{length}b")
    assert len(bits) == length == len(triples)
    sign = dict(zip(triples, map(int, bits)))
    for i, j, k, value in (*PINS, *row["sibling_signs"]):
        if (i, j, k) in sign:
            assert sign[i, j, k] == value
    for packet in itertools.combinations(vertices, 4):
        q = [sign[t] for t in itertools.combinations(packet, 3)]
        assert sum(a != b for a, b in zip(q, q[1:])) <= 1
    chains = set()
    for n in (3, 4, 5, 6):
        for subset in itertools.combinations(vertices, n):
            colors = {sign[t] for t in itertools.combinations(subset, 3)}
            assert not (n == 5 and colors == {1})
            assert not (n == 6 and colors == {0})
            consecutive = {sign[subset[i:i+3]] for i in range(n-2)}
            if len(consecutive) == 1:
                chains.add((consecutive.pop(), n, subset[0], subset[-1]))
    witness = tuple(row["false5"])
    assert len(set(witness)) == 5 and tuple(sorted(witness)) == witness
    assert all(sign[t] == 0 for t in itertools.combinations(witness, 3))
    if omitted:
        for lo, hi in itertools.combinations(vertices, 2):
            assert not ((0, 4, lo, hi) in chains and (1, 4, lo, hi) in chains)
            assert not ((0, 5, lo, hi) in chains and (1, 3, lo, hi) in chains)

if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("models.json").read_text())
    assert len(rows) == 20
    assert [r["omitted"] for r in rows[:16]] == [[i] for i in range(16)]
    expected = [[(3,4,5,a),(7,9,10,b)] for a in (0,1) for b in (0,1)]
    assert [[tuple(pin) for pin in r["sibling_signs"]] for r in rows[16:]] == expected
    assert all(not r["omitted"] for r in rows[16:])
    for row in rows:
        check(row)
    print("All 16 deletion countermodels and all four R1 sign cases passed.")
