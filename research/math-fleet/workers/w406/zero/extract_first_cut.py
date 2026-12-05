"""Extract the finite W114 zero policy computation for a Lean-core diagnostic."""
import argparse
from pathlib import Path


def span(source, start, end):
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError(f"unexpected boundaries: {start!r}, {end!r}")
    left = source.index(start)
    return source[left:source.index(end, left)]


def module_body(source):
    # Keep every declaration; the original full project separately checks their interfaces.
    return "\n".join(line for line in source.splitlines() if not line.startswith("import "))


def build(repo):
    workers = repo / "research/math-fleet/workers"
    inherited = workers / "w114/runs/20261205-erdos1052-43-certificate/development"
    repaired = workers / "w406/zero/modules"
    checker = (repaired / "CompactCheck.lean").read_text()
    zero = (inherited / "ZeroThree.lean").read_text()
    original_cut = (inherited / "ZeroCutKernel.lean").read_text()
    source = [
        "import Std\n\nlocal notation \"ℕ\" => Nat\nset_option maxRecDepth 32768",
        module_body((workers / "w406/positive/ProofSort.lean").read_text()),
        span(zero, "/- SPDX-License", "/-! Fast pruned"),
        "namespace MathFleet.W114.ZeroThree",
        span(zero, "private def primList", "inductive Valid"),
        "abbrev State := ℕ × ℕ × ℕ × List ℕ\nabbrev successorList := genChildren\n"
        "abbrev compositeTest := isComp\nabbrev certExponent := eFor\n"
        "abbrev nodeTest := checkNode\nabbrev reconstructedGreedy := greedyA",
        span(checker, "structure LocalPrices", "theorem checkChildren_sound"),
        span(checker, "private def arrange", "private theorem mem_arrange"),
        span(checker, "def checkPolicyWith ", "theorem checkPolicyWith_sound"),
        "end MathFleet.W114.ZeroThree",
    ]
    for mod in ("CompactPrices", "DegreeCutoff", "Stream47", "StreamPrices47"):
        source.append(module_body((repaired / (mod + ".lean")).read_text()))
    source.append(module_body((inherited / "Branch47Data.lean").read_text()))
    source.append(span(original_cut, "namespace MathFleet.W114.ZeroCutKernel", "set_option maxRecDepth"))
    source.extend([
        "def firstDecoded := Stream47.zeroPolicy Branch47Data.packet root 8192 before",
        "#eval (firstDecoded.1.cutoff, firstDecoded.2.bit, firstDecoded.2.byte, "
        "firstDecoded.2.index, firstDecoded.2.next)",
        "#eval (replay.1, replay.2.bit, replay.2.byte, replay.2.index, replay.2.next)",
        "set_option maxRecDepth 32768 in\nset_option maxHeartbeats 10000000 in\n"
        "theorem first_cut_checks : replay = (true, afterCut) := by decide +kernel",
        "#print axioms first_cut_checks\nend MathFleet.W114.ZeroCutKernel",
    ])
    # The Lean-core diagnostic implements the usual natural-number list product directly.
    # The registered Mathlib replay leaves List.prod in the five original definitions.
    result = "\n\n".join(source).replace("xs.prod", "(xs.foldr Nat.mul 1)")
    return result + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("output", type=Path)
    opts = parser.parse_args()
    opts.output.write_text(build(opts.repo))
