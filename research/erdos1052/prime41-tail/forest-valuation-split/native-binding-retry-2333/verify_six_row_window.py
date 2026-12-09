"""Replay the independent six-chain window under the registered repeated-41 hypotheses."""
from math import isqrt
from pathlib import Path
import json

certificate = json.loads(Path(__file__).with_name("six-row-window.json").read_text())
core = {2, 3, 5, 7, 13, 41, 127, 163, 1303, 3301, 3361, 8191}
chains = {item["d"]: item["chain"] for item in certificate["chain_rows"]}
for d, chain in chains.items():
    for q in chain:
        assert q >= 2 and q not in core
        assert all(q % k for k in range(2, isqrt(q) + 1))
    assert pow(4, d, chain[0]) == chain[0] - 1
    assert all((a + 1) % b == 0 for a, b in zip(chain, chain[1:]))
    assert chain[-1] <= 18128
records = certificate["half_exponent_exclusions"]
assert [r["u"] for r in records] == list(range(1821, 1913, 2))
for r in records:
    u, d = r["u"], r["d"]
    assert u % d == 0
    if r["reason"] == "no3":
        assert d == 3
    elif r["reason"] == "residue":
        assert d % 8 in (5, 7)
    else:
        assert r["reason"] == "chain" and d in chains
assert 1913 % 3 and all(1913 % d for d in chains)
assert all(1913 % d or d % 8 in (1, 3) for d in range(1, 1914))
print("46 odd half-exponents excluded; 6 prime-chain rows verified; a >= 3826")
