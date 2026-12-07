#!/usr/bin/env python3
"""Extract the verified, independently authored convex classification source prefix."""
import argparse
from hashlib import sha256
from pathlib import Path

CANONICAL_URL = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/f4d47a3d6b2669d176ee3e05ba47c4559a953984/proofs/erdos-132.R1.H1.R1.H3.lean"
PROVIDERS = {
    "56182fcab706f4820f48bbb56bfca8650b5b7cb5fc63b47460d132a8661b5e7b": (
        "19fed62a92383e535b6237c97ab66aa61ca126197523f29d0040f150317c7c72", CANONICAL_URL
    ),
    "744db595e7632516e2498a7e19bbb677adf61ac6e631d947b898876eac97af8b": (
        "c864a136a44554466cbd08e31c00201b96b61c649b1588560228175233b834c4",
        "https://raw.githubusercontent.com/uwe-schwarz/open-math-agents/7c4301714202b2599f152c6be982a301a6b3efed/proofs/erdos-132.R1.H1.R1.H3.lean"
    )
}
PART_TEN = b"/-!\n# PART 10 (experiment E-59):"
UPSTREAM_IMPORT = b"import OMAReductions.R_erdos_132_R1_H1_R1\n"


def prepare(source_path: Path, output_path: Path) -> None:
    original = source_path.read_bytes()
    source_hash = sha256(original).hexdigest()
    if source_hash not in PROVIDERS:
        raise ValueError("unrecognized classification source")
    expected, origin = PROVIDERS[source_hash]
    if original.count(PART_TEN) != 1 or not original.startswith(UPSTREAM_IMPORT):
        raise ValueError("classification section or import boundary mismatch")
    prefix = original.split(PART_TEN, 1)[0].removeprefix(UPSTREAM_IMPORT)
    if sha256(prefix).hexdigest() != expected or not prefix.rstrip().endswith(b"end E133"):
        raise ValueError("incomplete or altered convex classification prefix")
    output_path.write_bytes(prefix)
    print(f"source {origin}")
    print(f"{source_hash}  {source_path}")
    print(f"{expected}  {output_path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help=CANONICAL_URL)
    parser.add_argument("output", type=Path, help="destination ConvexRigidityPublished.lean")
    options = parser.parse_args()
    prepare(options.source, options.output)
