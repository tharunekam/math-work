"""Emit the memory-bounded producer for a compact 22-mask candidate.

The producer streams preorder decisions into 128-token words and 256-word
blocks. Its output is still numeric data, checked by the ordinary kernel.
"""
from pathlib import Path
import argparse
import hashlib
import json
from emit import MASKS, OPTIONS, HERE
from compact_witness import compact


def stream_blocks(strategy, mixed, stream):
    prefix = strategy.split("def build (modelAt : Nat → ModelWitness)", 1)[0]
    assert "private def chooseSym" in prefix
    rows = mixed.split("namespace Cage70.Checker.Composition", 1)[1].split(
        "/-- Model words are stored", 1)[0]
    producer = stream.split("/-- Output is built", 1)[1].split(
        "end Cage70.Checker.Program", 1)[0]
    reader = stream.split("namespace Cage70.Checker.Composition", 1)[1]
    return (
        "namespace Cage70.Checker.Composition\n" + rows +
        "end Cage70.Checker.Composition\n\n" +
        "namespace Cage70.Checker\nnamespace Program\n" + prefix +
        "/-- Output is built" + producer +
        "end Program\nend Cage70.Checker\n\n" +
        "namespace Cage70.Checker.Composition\n" + reader
    )


def full_candidate(source, witness, mixed, stream, selected=None):
    source, counts = compact(source, witness)
    assert sum(counts.values()) == 632
    source = source.replace("import Mathlib\n", "import Mathlib\nimport Mathlib.Tactic.Eval\n", 1)
    marker = "namespace Cage70.Checker\n/-! The deterministic strategy produces an ordinary Cert."
    before, program = source.split(marker, 1)
    strategy = program.split("namespace Program\n", 1)[1].split("end Program", 1)[0]
    buckets = program.split("end Program", 1)[1].split(OPTIONS + "def exactProgram", 1)[0]
    tail = program.split(OPTIONS + "theorem programMask4382", 1)[1]
    output = [before.rstrip(), "", stream_blocks(strategy, mixed, stream),
              "namespace Cage70.Checker", buckets.rstrip(), "",
              "open _root_.Cage70.Checker.Composition", ""]
    active = list(range(22)) if selected is None else [MASKS.index(mask) for mask in selected]
    for index in active:
        mask = MASKS[index]
        output += [OPTIONS + f"private def stream{mask} : List (List Nat) × List Nat :=",
                   f"  eval% (Program.streamFromSeed allModelAt 96 (seed (rep {index}) true) (seed (rep {index}) false))", ""]
    if selected is None:
        output += [OPTIONS + "def exactProgram (k : Fin 22) : Cert :=", "  match k.val with"]
        for index in active:
            output += [f"  | {index} => fromPacket 96 stream{MASKS[index]}"]
        output += ["  | _ => .deadPoint 0", ""]
        assert tail.count("= true := by rfl") == 22
        output.append(OPTIONS + "theorem programMask4382" + tail.replace(
            "= true := by rfl", "= true := by decide +kernel"))
    else:
        for index in active:
            mask = MASKS[index]
            output += [OPTIONS + f"theorem streamMask{mask} :",
                       f"    checkFrom b c (fromPacket 96 stream{mask})",
                       f"      (seed (rep {index}) true) (seed (rep {index}) false) = true := by",
                       "  decide +kernel", f"#print axioms streamMask{mask}", ""]
        output += ["end Cage70.Checker", ""]
    return "\n".join(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--mask", type=int, choices=MASKS, action="append")
    parser.add_argument("--mixed", type=Path, default=HERE.parent / "mixed" / "ClassifierMixedData.lean")
    parser.add_argument("--stream", type=Path, default=HERE / "ClassifierStream.part")
    parser.add_argument("--witness", type=Path, default=HERE / "CompactWitness.part")
    args = parser.parse_args()
    baseline = args.baseline.read_bytes()
    assert hashlib.sha256(baseline).hexdigest() == "75adc6b2d8c2d28429b85fd24399e247732c910dacf1b9bf474ed2077598fe15"
    result = full_candidate(baseline.decode(), args.witness.read_text(),
                            args.mixed.read_text(), args.stream.read_text(), args.mask).encode()
    if args.mask is None:
        assert len(result) <= 512 * 1024
        assert result.count(b"theorem OMA.solution :") == 1
        assert result.count(b"theorem programMask") == 22
        assert result.count(b"eval% (Program.streamFromSeed ") == 22
    args.output.write_bytes(result)
    print(json.dumps({"mode": "finite_diagnostic" if args.mask else "full_candidate",
                      "masks": args.mask or MASKS, "source_sha256": hashlib.sha256(result).hexdigest(),
                      "source_bytes": len(result), "verified": False,
                      "note": "Source emission alone proves no theorem. Run the unchanged checker separately."}))


if __name__ == "__main__":
    main()
