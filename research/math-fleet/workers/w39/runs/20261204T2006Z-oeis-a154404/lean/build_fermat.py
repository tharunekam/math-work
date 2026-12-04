"""Generate a kernel-checkable Fermat failure using modular residues supplied by the search."""

import argparse
from pathlib import Path


def build(r, base):
    if r < 3 or base < 0:
        raise ValueError("expected a nonnegative base and residual at least three")
    value = 1
    steps = []
    for bit in bin(r)[2:]:
        value = value * value * (base if bit == "1" else 1) % r
        steps.append(f"({'true' if bit == '1' else 'false'}, {value})")
    if value == base % r:
        raise ValueError("the selected base gives no Fermat failure")
    chain = "[" + ", ".join(steps) + "]"
    return "\n".join([
        "import FermatCertificate", "", "namespace HouZengFermatRegression", "",
        "open HouZengCertificate HouZengPratt", "",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 4000000", "",
        f"private def steps : List (Bool × ℕ) := {chain}", "",
        f"theorem example_evidence : RejectionEvidence {r} := by",
        f"  exact .fermat {base} steps (by decide) (by decide) (by decide)", "",
        f"theorem example_rejected : Rejected {r} := evidence_iff_rejected.mp example_evidence",
        "", "end HouZengFermatRegression", "",
    ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("residual", type=int)
    parser.add_argument("base", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(build(args.residual, args.base))
