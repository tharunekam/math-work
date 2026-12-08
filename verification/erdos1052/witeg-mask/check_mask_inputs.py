"""Compare the three packed exclusion tables with witeg4's published JSON rows.

Usage: python check_mask_inputs.py <original data directory> <WitegMaskTables.lean>
The original directory is research/erdos1052-cross-suppliers at commit
034fdec6eba2c93598a0d676314e1681242430b4 of witeg4/open-math-agents.
"""
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

FILES = {
    "baseTable": "even-base-exclusions.json",
    "residueTable": "even-residue-exclusions.json",
    "strongerTable": "even-at-53.json",
}
CANONICAL_MASK_SHA = "058485ee14a5d3b2bba580d3815328919f2b17f5b8d64512d7e5ec46679b0d1c"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("module", type=Path)
    args = parser.parse_args()
    source = args.module.read_text()
    source_numbers = dict(re.findall(r"^def (\w+) : Nat := (\d+)$", source, re.M))
    info = {}
    excluded = []
    for field, name in FILES.items():
        raw = (args.original / name).read_bytes()
        rows = json.loads(raw)
        bases = [w for w, _ in rows]
        packed = sum(1 << ((w - 2629) // 4) for w in bases)
        assert packed == int(source_numbers[field])
        assert packed.bit_count() == len(bases)
        excluded.extend(bases)
        info[name] = {"sha256": sha256(raw).hexdigest(), "rows": len(rows)}
    name = "remaining-at-53.json"
    raw = (args.original / name).read_bytes()
    survivors = json.loads(raw)
    info[name] = {"sha256": sha256(raw).hexdigest(), "rows": len(survivors)}
    universe = [w for w in range(2629, 24990, 4)
                if all(w % d for d in range(2, isqrt(w) + 1))]
    assert sorted(excluded + survivors) == universe
    survivors = set(survivors)
    canonical = int(source_numbers["registeredMask"])
    assert sha256(str(canonical).encode()).hexdigest() == CANONICAL_MASK_SHA
    assert all(bool((canonical >> rank) & 1) == (w in survivors)
               for rank, w in enumerate(universe))
    assert canonical.bit_length() <= len(universe)
    print(json.dumps({"inputs": info, "prime_bases": len(universe),
                      "excluded": len(excluded), "survivors": len(survivors),
                      "canonical_mask_decimal_sha256": CANONICAL_MASK_SHA}, indent=2))


if __name__ == "__main__":
    main()
