"""Build the full H2 candidate and two standalone Lean-core search modules."""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
UPSTREAM = HERE.parent.parent / "upstream"
BOARD_SHA256 = "8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15"
ENDPOINT_SHA256 = "5e0960b0a676b0824968ac5133311321ba33f5d6933a17cd3d670995335023a3"


def span(text, first, after):
    start = text.index(first)
    return text[start:text.index(after, start)]


def generate():
    source = (UPSTREAM / "original-board.lean").read_text()
    endpoint = (UPSTREAM / "P118Endpoint.lean").read_text().rstrip() + "\n"
    assert hashlib.sha256(source.encode()).hexdigest() == BOARD_SHA256
    assert hashlib.sha256(endpoint.encode()).hexdigest() == ENDPOINT_SHA256
    endpoint = endpoint[:endpoint.index("/-!")] + endpoint[endpoint.index("namespace Green14P118"):]

    foundation = span(source, "private def board :", "private def selectRows").replace("private ", "")
    foundation = foundation.replace("lt_or_gt_of_ne hne", "(show p < q ∨ q < p by omega)")
    foundation = foundation.replace("true_and,", "Bool.true_and,")
    foundation = foundation.replace("by simp [stride]; exact hne", "by change 4*p ≠ 4*q; omega")
    foundation = foundation.replace("simpa only [h, Action.Sound] using good", "simp only [h, Action.Sound] at good", 1)
    proof_names = ["no_red_middle", "pointBit", "avoid_correct", "erase_compatible", "choose_compatible",
                   "base_hit", "hits", "raw_sound", "preferAction_sound", "actionFromRow_sound", "checkWith_sound"]
    for name in proof_names:
        foundation = re.sub(r"(?m)^def " + name + r"\b", "theorem " + name, foundation)

    sweep = (UPSTREAM / "PropagationSound.lean").read_text()
    end_line = "  simp only [pairStage, stage_eq]"
    start = sweep.index("def stage ")
    stage = sweep[start:sweep.index(end_line, start) + len(end_line)] + "\n"
    pilot = (HERE.parent / "StagedLookup1146.lean").read_text()
    search = span(pilot, "private def freeze", "private def walk").replace("private ", "")
    body = (HERE / "lookup_body.lean.inc").read_text()
    core_imports = "prelude\nimport Init.Data.Nat.Bitwise.Lemmas\nimport Init.Data.Fin.Lemmas\nimport Init.Omega\nimport Init.RCases\n"
    opened = "namespace Green14Lookup\n"
    closing = "\nend Green14Lookup\n"
    (HERE / "LookupFoundation.lean").write_text(core_imports + opened + stage + foundation + closing)
    (HERE / "CheckedLookup.lean").write_text("import LookupFoundation\n" + opened + search + body + closing)

    plans = json.loads((HERE / "plans.json").read_text())
    states_and_cases = span(source, "private def mask118", "theorem exactTarget")
    def use_staged_check(match):
        number = match.group(1)
        hint = ",".join(str(p if p >= 0 else 255) for p in plans.get(number, []))
        return f"visit_sound #[{hint}] 218 t118_{number} 0"
    states_and_cases, replacements = re.subn(r"check_sound 218 t118_(\d+) 0", use_staged_check, states_and_cases)
    assert replacements == 924
    states_and_cases = states_and_cases.replace("private theorem obstruction118 : BoardObstruction 118",
                                                "theorem obstruction118 : Green14P118.BoardObstruction")
    upper_rules = span(source, "private def splitClosed", "private def mask117")
    claim = "theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := Green14P118.endpoint118 Green14Lookup.obstruction118\n"
    candidate = endpoint + "\n" + opened + stage + foundation + search + body.replace("#print axioms visit_sound", "")
    candidate += upper_rules + states_and_cases + closing + "\n" + claim
    encoded = candidate.encode()
    assert len(encoded) <= 524288
    (HERE / "H2-candidate.lean").write_bytes(encoded)
    print(json.dumps({"candidate_bytes": len(encoded), "candidate_sha256": hashlib.sha256(encoded).hexdigest(),
                     "residual_obligations": replacements, "residuals_with_hints": len(plans)}))


if __name__ == "__main__":
    generate()
