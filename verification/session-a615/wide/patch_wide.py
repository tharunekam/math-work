"""Replace only the bounded successor computation and its soundness proof.

The earlier proof still handles n != 35. The 35-row branch uses the generic
Wide35.step_sound theorem; no search result or evaluator is trusted here.
"""
from pathlib import Path
import argparse
import hashlib
import json


ENTRY = """private def stepMask (n mat fuel bits : ℕ) : ℕ :=
  if n = 35 then Wide35.step mat bits else sparseStep n mat fuel bits

"""
PROOF = """private lemma stepMask_sound (n mat fuel bits v : ℕ)
    (hv : (stepMask n mat fuel bits).testBit v = true) :
    ∃ u < n, bits.testBit u = true ∧ (rowMask n mat u).testBit v = true := by
  by_cases h : n = 35
  · subst n
    rw [stepMask, if_pos rfl] at hv
    exact Wide35.step_sound hv
  · rw [stepMask, if_neg h] at hv
    exact sparseStep_sound n mat fuel bits v hv

"""


def patch(source, classifier, helper):
    before = classifier[ classifier.index("private def stepMask "):
                         classifier.index("private def distForb ") ]
    proof = classifier[ classifier.index("private lemma stepMask_sound "):
                        classifier.index("private lemma no_walk3 ") ]
    defn = before.replace("stepMask", "sparseStep") + helper.strip() + "\n\n" + ENTRY
    sound = proof.replace("stepMask", "sparseStep") + PROOF
    assert source.count(before) == 1 and source.count(proof) == 1
    output = source.replace(before, defn).replace(proof, sound)
    assert output.count("namespace Wide35") == 1
    return output


def fixture(literal):
    state = literal.split("def benchmarkState : InputState := ⟨", 1)[1].split("⟩", 1)[0].split(", ")
    assert len(state) == 4 and all(w.startswith("0x") for w in state)
    witness = literal.split("def benchmarkCert : Cert := ", 1)[1].split("\n", 1)[0]
    assert witness.count("Cert.") == 255
    return "\n".join([
        "import ClassifierWideSym", "", "namespace Cage70.Checker", "open CageWitness.Examples",
        "def benchmarkCert : Cert := " + witness, "",
        "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
        "theorem benchmark : check b c benchmarkCert " + " ".join(state) + " = true := by",
        "  decide +kernel", "#print axioms benchmark", "", "end Cage70.Checker", ""
    ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("classifier", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--helper", type=Path, default=Path(__file__).with_name("Wide35.part"))
    args = parser.parse_args()
    output = patch(args.source.read_text(), args.classifier.read_text(), args.helper.read_text())
    args.output.write_text(output)
    print(json.dumps({"bytes": len(output.encode()), "sha256": hashlib.sha256(output.encode()).hexdigest()}))
