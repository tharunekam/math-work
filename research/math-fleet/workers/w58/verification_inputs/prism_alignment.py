"""Check adjacent-radius alignment, Q5 prism encodings, and actual geometric witnesses."""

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
    "research/math-fleet/workers/w58/local_degree/RootedDimensionAlignment.lean": "c7ad8f276989731b8a271dcf8acab3e75aa06dc8",
    "research/math-fleet/workers/w58/certificates/q5/CubeSatAxes.lean": "8279ea481b5c9816b6e7742ff9576cfcddf8fbbf",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoIncidenceCNF.lean": "bc929cdd0939c4a149d31e5d13a674046002f00b",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismCertificate.lean": "4091ff0b626df7fbe089ac9dd603c5be8a40eddc",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismGraph.lean": "dc55491627fc6471c1a71e9b1633f9c50fa9b840",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismMask.lean": "71d3a16ce2ee6c993e33dcfd151fb7cff2b63d11",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismRelative.lean": "cd4e2f8a22ad1c88b4b722367aa32e68fd45d83e",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismLayer.lean": "b7989426df0c1870b3e5b4a198d58db7153af230",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/DualPrismStars.lean": "a2c0b21f76afd1ab3fa8f4a0921963d836be583f",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/FourFacetGeometry.lean": "4d77d54440087e3314fb3d40582ea00814c0abd6",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/FourFacetGraph.lean": "a40d05d78315f53517f46b82be8824cb8904f3ec"
}
CHECKER.PRIOR_ARTIFACTS = []

if __name__ == "__main__":
    actions = {"cache": CHECKER.cache, "check": CHECKER.check, "receipt": CHECKER.receipt}
    if len(sys.argv) != 2 or sys.argv[1] not in actions:
        raise SystemExit("expected one of cache, check, receipt")
    raise SystemExit(actions[sys.argv[1]]())
