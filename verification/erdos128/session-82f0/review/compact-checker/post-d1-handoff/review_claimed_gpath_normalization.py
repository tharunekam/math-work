#!/usr/bin/env python3
"""Check the exact proof-only normalization delta; no source writes or Lean."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[6]
HERE = Path(__file__).resolve().parent
SOURCE = ROOT / "lemmas/E128Session82f0/GPathSupport"


def binding(path):
    raw = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


final = (SOURCE / "Defs.lean").read_bytes()
assert len(final) == 7214
assert hashlib.sha256(final).hexdigest() == "a22c81e0bf03210692919e28196fa33dc44336913680d00b33c8c5c5b36750ec"
replacements = [
    ("  norm_num [mass, Fin.sum_univ_succ, Fin.succ] ; ring1!",
     "  simp [mass, Fin.sum_univ_succ, add_assoc]", 1),
    ("  norm_num [selected, Fin.sum_univ_succ, Fin.succ, Nat.testBit_eq_decide_div_mod_eq] ; ring1!",
     "  norm_num [selected, Fin.sum_univ_succ]\n  ring", 1),
    ("  norm_num [W160Interpolation.edge, rel, neighbors, energy, Fin.sum_univ_succ,\n    Fin.succ, Nat.testBit_eq_decide_div_mod_eq] ; ring1!",
     "  norm_num [W160Interpolation.edge, rel, neighbors, energy, Fin.sum_univ_succ]\n  ring", 1),
    ("[independentMask, masks, Fin.sum_univ_succ, Fin.succ,\n        Nat.testBit_eq_decide_div_mod_eq, add_assoc]",
     "[independentMask, masks, Fin.sum_univ_succ, add_assoc]", 16),
]
old = final.decode("utf-8")
for new, original, count in replacements:
    assert old.count(new) == count, (new, old.count(new), count)
    old = old.replace(new, original)
old = old.encode("utf-8")
assert len(old) == 6274
assert hashlib.sha256(old).hexdigest() == "efc5f49296e7ad01c6345be998442a8e398956cbd28989bfd7e4810663192794"
for name, sha in {
    "Maps.lean": "f9cdec041d71fe8e6132804e99740b6dd7d36878b5d1a2f4a2d067de16a725e1",
    "Bridge.lean": "c3977ba0e9b4abe608a1359453936bdd0b44027fc3ec222bd0a5abd61dafa4df",
}.items():
    assert binding(SOURCE / name)["sha256"] == sha
initial = HERE / "claimed-gpath-source-review.json"
assert binding(initial)["sha256"] == "7f9f98435700af466b9706eed3bbb3fe29a332bf3fe8b01987ff37f1a92405b6"
report = {
    "kind": "INDEPENDENT_GPATH_PROOF_NORMALIZATION_DELTA_REVIEW",
    "session_id": "sess-20261211-2255-82f0",
    "status": "EXACT_PROOF_ONLY_DELTA_REVIEW_PASS_LEAN_PENDING",
    "initial_source_review": binding(initial),
    "source_files": [binding(SOURCE / name) for name in ["Defs.lean", "Maps.lean", "Bridge.lean"]],
    "root_normalization_record": binding(ROOT / "verification/erdos128/session-82f0/gpath-support/normalization-review.json"),
    "inverse_replacements": [{"new": new, "original": original, "count": count} for new, original, count in replacements],
    "reconstructed_initial_defs": {"bytes": len(old), "sha256": hashlib.sha256(old).hexdigest()},
    "all_statements_and_finite_data_unchanged": True,
    "maps_and_bridge_byte_identical": True,
    "notes": [
        "Only three finite-sum proof scripts and the sixteen exact mask-bound simplifications change.",
        "Fin.succ normalization, the existing Nat.testBit division/modulo theorem and ring1! do not alter any statement, coefficient, graph or selected support.",
        "The three proof sequences use semicolon; no linter setting is disabled.",
        "Endpoint still includes all sixteen weak bounds, normalized mass, heavy condition and Extreme. The conditional adapter still has the single exact donor premise and its selected support condition.",
        "This is source review only; strict compilation, fresh kernel, literal-type and axiom gates remain necessary."
    ],
    "source_changes_by_reviewer": [], "lean_acceptance": False, "registered_stock_verdict": None
}
print(json.dumps(report, indent=2, sort_keys=True))
