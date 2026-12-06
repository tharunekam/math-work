"""Pinned kernel replay of the two finite empty-incidence exclusions."""

import hashlib
import importlib.util
import pathlib
import sys

HARNESS = pathlib.Path(__file__).with_name("portable_kernel.py")
EXPECTED_HARNESS_SHA256 = "85aca2a49f27bbadafa5228ebaf787b664d27beb9f28c4ab7b59d76cf1c2bf82"
if hashlib.sha256(HARNESS.read_bytes()).hexdigest() != EXPECTED_HARNESS_SHA256:
    raise SystemExit("unexpected shared checker source")

SPEC = importlib.util.spec_from_file_location("w58_portable_kernel", HARNESS)
if SPEC is None or SPEC.loader is None:
    raise SystemExit("shared checker could not be loaded")
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)

CHECKER.PINNED = {
    "research/math-fleet/workers/w58/certificates/q5/CubeSatQ4.lean":
        "2abcdb55005306bc30fcf837054f114473968a2a",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoIncidenceCNF.lean":
        "eb5d53f68adf56d3cbb5564794449721e04b465f",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoDisjointCertificate.lean":
        "9cb48f2df37564665cceb093dd7c99876134bfd3",
}
CHECKER.PRIOR_ARTIFACTS = []

if __name__ == "__main__":
    actions = {"cache": CHECKER.cache, "check": CHECKER.check, "receipt": CHECKER.receipt}
    if len(sys.argv) != 2 or sys.argv[1] not in actions:
        raise SystemExit("expected one of cache, check, receipt")
    raise SystemExit(actions[sys.argv[1]]())
