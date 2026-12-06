"""Independently check geometric semantics, the bounded Q4 proof and row capacities."""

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
    "research/math-fleet/workers/w58/certificates/q5/CubeSatAxes.lean": "8279ea481b5c9816b6e7742ff9576cfcddf8fbbf",
    "research/math-fleet/workers/w58/certificates/q5/CubeSatRup.lean": "e74b07cbf89f1222393d0e32aecd11fcaaa3fd7a",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoIncidenceCNF.lean": "edf12eceb59a092699ce1c0c8441b0cfe98f2b37",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/LocalRup.lean": "012cca2929c0e9196ac566630fac310e40795322",
    "research/math-fleet/workers/w58/certificates/no_two_disjoint/NoTwoIncidenceQ4.lean": "f1833fd8f77c3d354694c6caae2d9e15bfdf316f",
    "research/math-fleet/workers/w58/no_two/EmptySquareRungs.lean": "31ab4b639ce00b250dad24bb0f9fc69551ffe11f",
    "research/math-fleet/workers/w58/no_two/NoTwoDegree.lean": "9c956d0e2250912a4fda0681ba1532b42c75f1e0",
    "research/math-fleet/workers/w58/rank_transport/NeighborDegreeProfiles.lean": "996d7b66818fab335377ae29980fac00ea95774a"
}
CHECKER.PRIOR_ARTIFACTS = []

if __name__ == "__main__":
    actions = {"cache": CHECKER.cache, "check": CHECKER.check, "receipt": CHECKER.receipt}
    if len(sys.argv) != 2 or sys.argv[1] not in actions:
        raise SystemExit("expected one of cache, check, receipt")
    raise SystemExit(actions[sys.argv[1]]())
