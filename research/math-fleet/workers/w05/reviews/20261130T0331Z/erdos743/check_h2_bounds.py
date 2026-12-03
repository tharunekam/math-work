"""Exact rational sanity checks for H2_MATH_PROOF_AUDIT.md.

These checks verify coefficient arithmetic, not the mathematical theorem or Lean.
Universal inequalities and their hypotheses are proved in the accompanying note.
"""
from fractions import Fraction as Q
from hashlib import sha1, sha256
from pathlib import Path
import json


def ratio(x):
    return f"{x.numerator}/{x.denominator}"


checks = {}


def record(name, actual, expected):
    assert actual == expected, (name, actual, expected)
    checks[name] = ratio(actual)


record("same_label_variance_coefficient", Q(1, 256) + Q(1, 128), Q(3, 256))
assert Q(3, 256) < Q(1, 64)
record("residual_cut_density_over_mu", Q(7, 8) - Q(1, 128) / Q(1, 8), Q(13, 16))
record("minimum_degree_over_mu_m", 1 - Q(1, 8) - Q(1, 128), Q(111, 128))
record("K_plus_h_over_mu_m", Q(9, 16) + Q(1, 8), Q(11, 16))
record("minimum_degree_slack_over_mu_m", Q(111, 128) - Q(11, 16), Q(23, 128))
record("large_cut_capacity_over_mu_m", Q(13, 16) * Q(7, 8), Q(91, 128))
record("large_cut_capacity_slack_over_mu_m", Q(91, 128) - Q(9, 16), Q(19, 128))
record("row_credit_coefficient", Q(4) * 2, Q(8))
record("column_credit_coefficient", Q(4) * 10 * Q(1, 2) * Q(5, 4), Q(25))
record("load_over_mu_squared_p_n", Q(50, 65536) + Q(3, 4096), Q(49, 32768))
record("B_over_mu_squared_p_n", Q(1, 2) / 128, Q(1, 256))
record("load_over_B", Q(49, 32768) / Q(1, 256), Q(49, 128))
record("budget_slack_over_B", 1 - Q(49, 128), Q(79, 128))
record("W_over_mu_cubed_m", Q(1, 2048) / 8, Q(1, 16384))
assert Q(1, 65536) < Q(1, 8192) < Q(1, 8)

base = Path(__file__).resolve().parent
artifacts = {}
expected = {
    "TargetReduction.lean": (
        "66668b714da69477fcc672afcba8906d04f32be6",
        "c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328",
    ),
    "FactorRelationBridgeCheck.lean": (
        "8e0bb295a8eaffa2b6330f5c8b555d0427422a0b",
        "f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf",
    ),
}
for name, (expected_blob, expected_digest) in expected.items():
    data = (base / name).read_bytes()
    blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    digest = sha256(data).hexdigest()
    assert blob == expected_blob, (name, blob)
    assert digest == expected_digest, (name, digest)
    artifacts[name] = {"bytes": len(data), "git_blob": blob, "sha256": digest}

print(json.dumps({
    "scope": "Exact rational coefficient arithmetic and immutable source-byte checks only",
    "rational_identities_checked": len(checks),
    "inequality_checks_passed": True,
    "coefficients": checks,
    "exact_source_artifacts": artifacts,
    "lean_check": "not_run",
    "official_check": "not_run",
}, indent=2, sort_keys=True))
