"""Pinned kernel checks for W58's empty-incidence and saturation modules."""

import hashlib
import importlib.util
import os
import pathlib
import sys

HARNESS = pathlib.Path(__file__).with_name("portable_kernel.py")
EXPECTED_HARNESS_SHA256 = "b611550a0cb5d6b09c7d5340ee6f6484af82f0b918a5ff818c0d158c8016d184"
if hashlib.sha256(HARNESS.read_bytes()).hexdigest() != EXPECTED_HARNESS_SHA256:
    raise SystemExit("unexpected shared checker source")

SPEC = importlib.util.spec_from_file_location("w58_portable_kernel", HARNESS)
if SPEC is None or SPEC.loader is None:
    raise SystemExit("shared checker could not be loaded")
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)

INCIDENCE_PINS = {
    "research/math-fleet/workers/w58/certificates/q5/CubeSatQ4.lean":
        "2abcdb55005306bc30fcf837054f114473968a2a",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoIncidenceCNF.lean":
        "eb5d53f68adf56d3cbb5564794449721e04b465f",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoDisjointCertificate.lean":
        "9cb48f2df37564665cceb093dd7c99876134bfd3",
}
SATURATION_PINS = {
    "research/math-fleet/workers/w58/no_two/EmptySquareRungs.lean":
        "31ab4b639ce00b250dad24bb0f9fc69551ffe11f",
    "research/math-fleet/workers/w58/no_two/NoTwoDegree.lean":
        "9c956d0e2250912a4fda0681ba1532b42c75f1e0",
    "research/math-fleet/workers/w58/no_two/EmptyLinkBounds.lean":
        "486336452048554508bc305deb1d7c0a07286f88",
    "research/math-fleet/workers/w58/no_two/SaturatedEmptyLink.lean":
        "11269709351e9823654e44a8adb74d0b7e68942a",
    "research/math-fleet/workers/w58/no_two/EmptyLinkReadback.lean":
        "d85214acbea9f33f64aeee80df3d752fc0fedd79",
    "research/math-fleet/workers/w58/no_two/EmptyCubeOperators.lean":
        "bd11149ca165f661fab95ab3ac01b963faf69f9a",
    "research/math-fleet/workers/w58/no_two/SaturatedCubeEnergy.lean":
        "b0346824f4c661b45e8926fbc9bd46cf375cb3d4",
    "research/math-fleet/workers/w58/no_two/SaturatedThroughNine.lean":
        "f82f14407d327cf4df2fa8d3dda32a38a3474920",
    "research/math-fleet/workers/w58/no_two/HarmonicDegree.lean":
        "6dc219a42d8c118ace2c99915880c0c6a49a4abf",
    "research/math-fleet/workers/w58/no_two/CubeDegreeDiagonal.lean":
        "7aefc002e245251608724b1a8b1ad44c548280e1",
}

TRANCHES = {"incidence": INCIDENCE_PINS, "saturation": SATURATION_PINS}
TRANCHE = os.environ.get("W58_KERNEL_TRANCHE", "incidence")
if TRANCHE not in TRANCHES:
    raise SystemExit("unknown W58 kernel tranche")
CHECKER.PINNED = TRANCHES[TRANCHE]
CHECKER.PRIOR_ARTIFACTS = []

if __name__ == "__main__":
    actions = {"cache": CHECKER.cache, "check": CHECKER.check, "receipt": CHECKER.receipt}
    if len(sys.argv) != 2 or sys.argv[1] not in actions:
        raise SystemExit("expected one of cache, check, receipt")
    raise SystemExit(actions[sys.argv[1]]())
