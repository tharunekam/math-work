"""Emit independently compiled blocks for the first 847-state zero certificate."""
import argparse
from pathlib import Path
import re
from extract_first_cut import module_body, span


def write_project(repo, output, batch_size):
    workers = repo / "research/math-fleet/workers"
    dev = workers / "w114/runs/20261205-erdos1052-43-certificate/development"
    new = workers / "w406"
    repaired = new / "zero/modules"
    zero = (dev / "ZeroThree.lean").read_text()
    forest = (dev / "Forest47.lean").read_text()
    chunks = (dev / "ChunkProof.lean").read_text()
    assembled = [
        'import Std\n\nlocal notation "ℕ" => Nat\nset_option maxRecDepth 32768',
        module_body((new / "positive/ProofSort.lean").read_text()),
        span(zero, "/- SPDX-License", "/-! Fast pruned"),
        "namespace MathFleet.W114.ZeroThree",
        span(zero, "private def primList", "inductive Cert"),
        "abbrev successorList := genChildren\nabbrev compositeTest := isComp\n"
        "abbrev certExponent := eFor\nabbrev nodeTest := checkNode\nabbrev reconstructedGreedy := greedyA",
        span(chunks, "abbrev StateValid", "theorem verifyChunk"),
        "end MathFleet.W114.ZeroThree",
    ]
    for name in ("CompactCheck", "CompactPrices", "DegreeCutoff", "Stream47", "StreamPrices47"):
        assembled.append(module_body((repaired / (name + ".lean")).read_text()))
    assembled.extend([
        "namespace MathFleet.W114.Forest47\nopen MathFleet.W114.Stream47 MathFleet.W114.ZeroThree",
        span(forest, "structure ZeroCut where", "structure PositiveCut where"),
        span(forest, "private def zeroCuts", "private structure PositiveAt"),
        span(forest, "def runZero ", "private abbrev positivePrices"),
        "end MathFleet.W114.Forest47",
    ])
    split = (new / "zero/cuts/SplitFirstCut.lean").read_text()
    start = split.index("private def state0 ")
    shared = span(split, "namespace MathFleet.W406.SplitFirstCut", "private def state0 ")
    assembled.append(shared.replace("private def packet", "def packet") + "\nend MathFleet.W406.SplitFirstCut")
    # Nat multiplication in this core-only Valid is extensionally the usual Mathlib List.prod.
    # The canonical SplitFirstCut file retains the original imported Valid and List.prod.
    out = "\n\n".join(assembled).replace("xs.prod", "(xs.foldr Nat.mul 1)")
    # Only the first docstring is module documentation in the concatenated diagnostic.
    first = out.index("/-!")
    out = out[:first+3] + out[first+3:].replace("/-!", "/-")
    output.mkdir(exist_ok=True, parents=True)
    (output / "Shared.lean").write_text(out+"\n")
    end = split.index("theorem firstCut_valid")
    groups = re.split(r"(?=private def state[0-9]+ : State :=)", split[start:end])
    groups = [part for part in groups if part.strip()]
    if len(groups) != 52:
        raise ValueError("expected all 52 disjoint local proof obligations")
    previous = "Shared"
    for i in range(0, len(groups), batch_size):
        name = f"Group{i//batch_size:02d}"
        body = "".join(groups[i:i+batch_size])
        # Proofs and checked boundaries are available to downstream .olean files.
        body = body.replace("private def ", "def ").replace("private theorem ", "theorem ")
        if i+batch_size >= len(groups):
            body += split[end:split.index("end MathFleet.W406.SplitFirstCut", end)]
            body += "\n#print axioms firstCut_valid\n"
        source = (f"import {previous}\n\nlocal notation \"ℕ\" => Nat\n"
                  "namespace MathFleet.W406.SplitFirstCut\n"
                  "open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree\n"
                  "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n\n"
                  + body + "\nend MathFleet.W406.SplitFirstCut\n")
        (output / (name+".lean")).write_text(source)
        previous = name


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--batch-size", type=int, default=4)
    args = parser.parse_args()
    if args.batch_size < 1:
        parser.error("batch size must be positive")
    write_project(args.repo.resolve(), args.output, args.batch_size)
