#!/usr/bin/env python3
"""Prepare the convex classifications from Uwe Schwarz's immutable public E-155 submission."""

import argparse
from hashlib import sha256
from pathlib import Path

SOURCE_COMMIT = "7c4301714202b2599f152c6be982a301a6b3efed"
SOURCE_URL = (
    "https://raw.githubusercontent.com/uwe-schwarz/open-math-agents/"
    + SOURCE_COMMIT
    + "/proofs/erdos-132.R1.H1.R1.H3.lean"
)
SOURCE_SHA256 = "744db595e7632516e2498a7e19bbb677adf61ac6e631d947b898876eac97af8b"
PROVIDER_SHA256 = "c864a136a44554466cbd08e31c00201b96b61c649b1588560228175233b834c4"
PART_TEN = b"/-!\n# PART 10 (experiment E-59):"
UPSTREAM_IMPORT = b"import OMAReductions.R_erdos_132_R1_H1_R1\n"


def prepare(source_path: Path, output_path: Path) -> None:
    original = source_path.read_bytes()
    if sha256(original).hexdigest() != SOURCE_SHA256:
        raise ValueError("E-155 source hash mismatch")
    if original.count(PART_TEN) != 1 or not original.startswith(UPSTREAM_IMPORT):
        raise ValueError("E-155 section or import boundary mismatch")
    prefix = original.split(PART_TEN, 1)[0].removeprefix(UPSTREAM_IMPORT)
    if sha256(prefix).hexdigest() != PROVIDER_SHA256:
        raise ValueError("generated convex classification module hash mismatch")
    if not prefix.rstrip().endswith(b"end E133"):
        raise ValueError("incomplete E133 namespace")
    output_path.write_bytes(prefix)
    print(f"{SOURCE_SHA256}  {source_path}")
    print(f"{PROVIDER_SHA256}  {output_path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help=SOURCE_URL)
    parser.add_argument("output", type=Path, help="destination ConvexRigidityPublished.lean")
    options = parser.parse_args()
    prepare(options.source, options.output)
