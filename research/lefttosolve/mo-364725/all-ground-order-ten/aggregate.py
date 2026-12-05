"""Validate and total the eight native order-ten simplex-boundary census receipts."""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DIGESTS = {
    "all_ground.cjs": "cef9a3d12438ef06ec4bcca2240af50acadb965a0a9ce981ed7fb19bf9ef1da8",
    "audit.cpp": "a40cb6f364f3b0ad20a836c25bc23cea5bf5a79cd0c836a674814744dca2b9b2",
}


def aggregate(receipts):
    if len(receipts) != 8:
        raise ValueError("expected eight residues")
    totals = [0] * 32
    trials = families = seeds = 0
    for k, rec in enumerate(receipts):
        assert (rec["part"], rec["modulus"], rec["generator_exit"], rec["audit_exit"]) == (k, 8, 0, 0)
        assert rec["sha256"] == DIGESTS
        seed = (539 + 7 - k) // 8
        g = rec["generator_stderr"].splitlines()
        assert g.count(f"seed partition {k} 8 539 {seed}") == 1
        assert g[-1] == f"final {k} 8 candidate {rec['examined']} accepted including interparent repetitions {rec['accepted']}"
        seeds += seed
        trials += rec["examined"]
        families += rec["accepted"]
        lines = rec["auditor_stdout"].splitlines()
        assert len(lines) == 3 and lines[0] == f"families {rec['accepted']} only_degree_two_candidates 0"
        assert lines[2] == "exceptions 0"
        assert re.fullmatch(r"determinant_histogram(?: [0-9]+){32}", lines[1])
        hist = list(map(int, lines[1].split()[1:]))
        assert hist == rec["histogram"] and not any(hist[5:])
        totals = [a+b for a,b in zip(totals,hist)]
    assert seeds == 539 and totals[4] > 0
    return {"residues": 8, "seed_orbits": seeds, "examined_extensions": trials,
            "accepted_row_families_with_repetitions": families, "signed_square_visits": sum(totals),
            "absolute_determinant_histogram_0_to_4": totals[:5], "absolute_determinant_above_4": 0}


if __name__ == "__main__":
    for name, expected in DIGESTS.items():
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == expected
    receipts = [json.loads((HERE / "native" / f"part-{k:02}.json").read_text()) for k in range(8)]
    print(json.dumps(aggregate(receipts), indent=2))
