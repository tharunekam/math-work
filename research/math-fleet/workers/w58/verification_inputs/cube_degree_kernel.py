"""Pinned canonical cube degree and saturation checks."""

import hashlib
import importlib.util
import pathlib
import sys

HARNESS = pathlib.Path(__file__).with_name("portable_kernel_base.py")
EXPECTED_HARNESS_SHA256 = "85aca2a49f27bbadafa5228ebaf787b664d27beb9f28c4ab7b59d76cf1c2bf82"
if hashlib.sha256(HARNESS.read_bytes()).hexdigest() != EXPECTED_HARNESS_SHA256:
    raise SystemExit("unexpected shared checker source")

SPEC = importlib.util.spec_from_file_location("w58_portable_kernel", HARNESS)
if SPEC is None or SPEC.loader is None:
    raise SystemExit("shared checker could not be loaded")
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)

CHECKER.PINNED = {
    "research/math-fleet/workers/w58/no_two/EmptySquareRungs.lean": "31ab4b639ce00b250dad24bb0f9fc69551ffe11f",
    "research/math-fleet/workers/w58/no_two/NoTwoDegree.lean": "9c956d0e2250912a4fda0681ba1532b42c75f1e0",
    "research/math-fleet/workers/w58/no_two/EmptyLinkBounds.lean": "7d037e7f6d6260824eb09f53a10d2cfbae0406b1",
    "research/math-fleet/workers/w58/no_two/SaturatedEmptyLink.lean": "af013a52b2e9d1ee90b4c71e98823c4e60ceecca",
    "research/math-fleet/workers/w58/no_two/EmptyLinkReadback.lean": "d85214acbea9f33f64aeee80df3d752fc0fedd79",
    "research/math-fleet/workers/w58/no_two/EmptyCubeOperators.lean": "72023447da573984f399dfc36316ffa7d5ed2c7a",
    "research/math-fleet/workers/w58/no_two/SaturatedCubeEnergy.lean": "b0346824f4c661b45e8926fbc9bd46cf375cb3d4",
    "research/math-fleet/workers/w58/no_two/SaturatedThroughNine.lean": "f82f14407d327cf4df2fa8d3dda32a38a3474920",
    "research/math-fleet/workers/w58/no_two/HarmonicDegree.lean": "6b44cfa2f8301e4d1b899ee7391ed78609c15c39",
    "research/math-fleet/workers/w58/no_two/CubeDegreeDiagonal.lean": "7aefc002e245251608724b1a8b1ad44c548280e1",
    "research/math-fleet/workers/w58/no_two/CubeFaceCondition.lean": "2dd1e103a56572cdc14fcbfcb3318d651455bc69"
}
CHECKER.PRIOR_ARTIFACTS = []

if __name__ == "__main__":
    actions = {"cache": CHECKER.cache, "check": CHECKER.check, "receipt": CHECKER.receipt}
    if len(sys.argv) != 2 or sys.argv[1] not in actions:
        raise SystemExit("expected one of cache, check, receipt")
    raise SystemExit(actions[sys.argv[1]]())
