#!/usr/bin/env python3
"""Independently check the q9497 numerical witness; this is not a Lean checker."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import sys

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parent
Q = 9497
R = 2098781476672189534162571189


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    raw = (ROOT / "input.txt").read_bytes()
    assert re.fullmatch(rb"[1-9][0-9]*\n", raw)
    n = int(raw)
    numerator = (1 << Q) + (1 << ((Q + 1) // 2)) + 1
    assert numerator % 5 == 0 and n == numerator // 5
    full = (1 << (2 * Q)) + 1
    assert 1 < R < n
    assert n % R == 0 and full % R == 0
    assert pow(2, 2 * Q, R) == R - 1
    assert R % 3 == 2 and R % 5 != 0

    discovery = json.loads((ROOT / "discovery.json").read_text())
    assert discovery["q"] == Q and discovery["part"] == "M"
    assert discovery["sigma"] == 9521014
    assert discovery["exit_code"] == 6 and not discovery["timeout"]
    assert discovery["input_sha256"] == sha(raw)
    assert discovery["command"][-2:] == ["500000", "50000000"]
    assert any(int(f["r"]) == R for f in discovery["factors"])
    output = (ROOT / "stdout.log").read_bytes()
    found = re.findall(rb"Factor found in step\s+\d+\s*:\s*(\d+)", output)
    assert R in map(int, found)
    assert (ROOT / "stderr.log").read_bytes() == b""

    files = ["input.txt", "discovery.json", "stdout.log", "stderr.log",
             "residue.txt", "search_driver.py", "audit.py"]
    result = {
        "status": "INDEPENDENT_ARITHMETIC_CHECK_PASSED",
        "formal_theorem_verified_by_this_script": False,
        "at_utc": datetime.now(timezone.utc).isoformat(),
        "q": Q, "witness": str(R), "exponent": 2 * Q,
        "r_mod_3": R % 3, "r_mod_5": R % 5,
        "pow_2_exponent_mod_r": str(pow(2, 2 * Q, R)),
        "full_integer_division_remainder": full % R,
        "input_division_remainder": n % R,
        "input_formula": "(2^9497 + 2^4749 + 1)/5",
        "full_quotient_decimal_sha256": sha(str(full // R).encode()),
        "input_quotient_decimal_sha256": sha(str(n // R).encode()),
        "primality_required_for_direct_criterion": False,
        "discovery_command": discovery["command"],
        "discovery_binary_sha256": discovery["ecm_sha256"],
        "discovery_exit_code": discovery["exit_code"],
        "artifacts": {name: sha((ROOT / name).read_bytes()) for name in files},
    }
    (ROOT / "independent-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
