"""Replay weighted repairs of the archived doubling trajectory."""
import argparse
import hashlib
import json
from pathlib import Path

import search
from weighted_frontier import trial


# Each tuple is (fixed-below cutoff, target horizon, MT19937 seed).
H4233 = "f29419b7a2aef2ed368a7bce0478e6533d3b776a8f2325daf89901981b496a14"
H4329 = "855d9352cd15462711df2dcd200e151e1116fa9304e9a79c4d41ec38b3ae5693"
H4363 = "d6bcdac893ece8799e9dd3ba5b1e0eb462b7e67f67935e29a8f7a388985b861e"
STEPS = (
    (2993, 4241, 367881555),
    (3457, 4273, 354145006),
    (3473, 4281, 654236512),
    (3801, 4305, 551157817),
    (4005, 4329, 742011359),
    (3529, 4330, 383308553),
    (4030, 4346, 3515179),
    (4046, 4352, 1071441202),
    (4052, 4353, 778980692),
    (2753, 4361, 494551084),
    (4050, 4363, 1),
    (4018, 4365, 860936668),
    (4020, 4373, 131834683),
)
INPUTS = {H4233: 4233, H4329: 4329, H4363: 4363}
CHECKPOINTS = {
    4329: H4329,
    4352: "e611eaa3efb3cd1f7fe809b7f67c5d9a3929e1fc3823f23565314f2455c341d4",
    4363: H4363,
    4373: "d7f92d5d56d0dd64ccfc31a1a5ef1b4c688f417e3a9d66c4b0b852384e24231a",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=90)
    args = parser.parse_args()
    digest = hashlib.sha256(args.input.read_bytes()).hexdigest()
    if digest not in INPUTS or args.seconds <= 0:
        parser.error("Provide an archived replay input and a positive trial budget")
    start, points = search.read(args.input, dyadic=False)
    for cut, horizon, seed in STEPS:
        if horizon <= start:
            continue
        result = trial(args.binary, points, cut, horizon, seed, args.seconds)
        if result is None:
            raise RuntimeError(f"Reached the trial budget at H{horizon}")
        points = result
        snapshot = json.dumps(search.certificate(horizon, points), separators=(",", ":")) + "\n"
        actual = hashlib.sha256(snapshot.encode()).hexdigest()
        if horizon in CHECKPOINTS and CHECKPOINTS[horizon] != actual:
            raise RuntimeError(f"H{horizon} differs from its archived source: {actual}")
        search.record(args.output, horizon, points, dyadic=False)
        print(f"H{horizon} sha256 {actual}")


if __name__ == "__main__":
    main()
