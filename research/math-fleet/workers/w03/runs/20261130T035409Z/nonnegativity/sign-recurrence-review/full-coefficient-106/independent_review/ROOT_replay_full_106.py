#!/usr/bin/env python3
"""Independent exact replay of the fixed 106 stress case and required base 53."""
from fractions import Fraction
from pathlib import Path
from math import prod
import hashlib
import importlib.util
import json


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    packet = here.parent
    engine_path = (here.parents[1] / "diagonal-uv-balance" /
                   "independent_review" / "ROOT_integer_core_replay.py")
    review_path = engine_path.with_name("ROOT_DEGREE_COMPLETE_UV_REVIEW.json")
    assert digest(review_path) == (
        "ae5f12044524cb0aebfe1f9c1e92c88ce4bd1eefe90283b473fc08440044d800")
    bindings = json.loads(review_path.read_text())["bindings"]
    engine_binding = next(x for x in bindings
                          if Path(x["path"]).name == engine_path.name)
    assert digest(engine_path) == engine_binding["sha256"]
    spec = importlib.util.spec_from_file_location("independent_integer_core",
                                                 engine_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    author_result_path = packet / "FULL_COEFFICIENT_106_RESULT.json"
    assert digest(author_result_path) == (
        "76c734a11a5bd82dfcbc4f1d2dd33a747efc207af85d7fcfee274113dcaa9814")
    expected = json.loads(author_result_path.read_text())
    pair106, trace106 = module.complete_pair(106, 11)
    pair53, trace53 = module.complete_pair(53, 5)
    forced2, trace_forced2 = module.complete_pair(53, 5, {2})
    forced53, trace_forced53 = module.complete_pair(2, 1, {53})
    forced_both, trace_forced_both = module.complete_pair(1, 1, {2, 53})
    h106 = pair106["squarefree_H_n"]
    e53 = pair53["squarefree_H_n"]
    assert len(trace106["all_primes"]) == 27
    assert forced2["squarefree_H_n"] == -3 * e53
    assert forced53["squarefree_H_n"] == Fraction(1, 2)
    assert forced_both["squarefree_H_n"] == 0
    correction = (forced2["squarefree_H_n"] / 6
                  + forced53["squarefree_H_n"] / (53 * 54))
    assert correction == -e53 / 2 + Fraction(1, 5724)
    e106 = h106 + correction
    a53 = 3 * e53
    a106 = h106 + Fraction(1, 5724)
    defect = a106 - a53 / 4
    assert defect == e106 - e53 / 4

    base = here.parents[2]
    candidates = [
        base / "nonnegativity-research" / "w10-counterexample-106-input.json",
        base / "w10-counterexample-106-input.json",
    ]
    existing = [p for p in candidates if p.is_file()]
    assert len(existing) == 1
    q4_path = existing[0]
    assert digest(q4_path) == (
        "c0027a6f8c40b34f2b08e53e91c0f8d25786bf46206b7e29f4764059ba2fafe9")
    q4_data = json.loads(q4_path.read_text())["exact_E4"]
    q4 = Fraction(q4_data["numerator"], q4_data["denominator"])
    remainder = e106 - q4
    scale106 = 106 * prod(p + 1 for p in trace106["all_primes"])
    scale53 = 53 * prod(p + 1 for p in trace53["all_primes"])
    integer106, integer53 = e106 * scale106, e53 * scale53
    assert integer106.denominator == integer53.denominator == 1
    computed = {
        "squarefree_H_106": h106,
        "full_e_53": e53,
        "full_e_106": e106,
        "degree_106_prime_power_correction": correction,
        "full_odd_A_53": a53,
        "full_odd_A_106": a106,
        "actual_quarter_defect_A106_minus_A53_over4": defect,
        "known_complete_Q4_106": q4,
        "complete_cross_order_remainder_e106_minus_Q4_106": remainder,
        "catalogue_b_53": integer53,
        "catalogue_b_106": integer106,
    }
    for name, value in computed.items():
        assert value == Fraction(expected[name]), name
    assert q4 < 0 < e106 and defect > 0 and remainder > -q4
    result = {
        "verdict": "PASS",
        "scope": "Independent root integer-polynomial replay of106 and53 plus "
                 "only their necessary conditional terms; no Q4 enumeration.",
        "author_result_sha256": digest(author_result_path),
        "root_engine_sha256": digest(engine_path),
        "checker_sha256": digest(Path(__file__)),
        "known_Q4_source_sha256": digest(q4_path),
        "different_core_thresholds": {"106": 11, "53": 5},
        "traces": [trace106, trace53, trace_forced2,
                   trace_forced53, trace_forced_both],
        "exact_values": {k: str(v) for k, v in computed.items()},
        "catalogue_scales": {"53": str(scale53), "106": str(scale106)},
        "universal_sign_claim": False,
        "positive_interval_claim": False,
    }
    output = here / "ROOT_FULL_106_REPLAY.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "verdict": result["verdict"], "e106": str(e106),
        "b106": str(integer106),
        "quarter_defect": str(defect),
        "result_sha256": digest(output),
    }))


if __name__ == "__main__":
    main()
