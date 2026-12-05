#!/usr/bin/env python3
"""Replay fifth-site phases for all proper prime powers from seven through 127."""

import json
from pathlib import Path
import sys

from verify_quartic_extensions import verify


# Each row gives q and the first empty exponent in its archived Bose chart.
PHASES = {8:43,9:16,16:61,25:532,27:429,32:502,49:256,64:1750,81:6161,121:9363,125:10774}


def main():
    archive = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("quartic-extension-certificates.json")
    picked = {r["q"]: r for r in json.loads(archive.read_text()) if r["q"] in PHASES}
    assert set(picked) == set(PHASES)
    reports = []
    for q, phase in PHASES.items():
        for j in (0, 1):
            row = dict(picked[q], method="explicit-empty-arc", phase=(phase + j) % (q*q - 1))
            verify(row)
        reports.append({"q": q, "start": phase, "length": 2*q + 3})
    print(json.dumps({"verified": len(reports), "arcs": reports}, indent=2))


if __name__ == "__main__":
    main()
