"""Emit a single-file certificate-data candidate or a selected finite diagnostic.

The unchanged registered signature is used for full mode; full mode is still
subject to the original standard checker, hardware, and wall-clock budget.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
from compact_witness import compact

MASKS = [4382,4396,4397,4398,4412,4414,4458,4459,4668,4669,4680,
         4681,4683,4697,4698,4699,4700,4702,4732,4954,4970,4972]
OPTIONS = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
HERE = Path(__file__).resolve().parent


def inline(source):
    return "\n".join(line for line in source.splitlines()
                     if not line.startswith(("import ", "#print ")))


def render(baseline, encoding, mixed, witness, selected=None):
    source, counts = compact(baseline, witness)
    assert sum(counts.values()) == 632
    assert source.startswith("import OMAReductions.")
    source = source.replace("import Mathlib\n", "import Mathlib\nimport Mathlib.Tactic.Eval\n", 1)
    marker = OPTIONS + "theorem programMask4382"
    before, after = source.split(marker)
    assert before.count("def exactProgram (k : Fin 22)") == 1
    before = before.replace("def exactProgram (k : Fin 22)", "def produceProgram (k : Fin 22)")
    output = [before.rstrip(), "", "end Cage70.Checker", "",
              inline(encoding), "", inline(mixed), "", "namespace Cage70.Checker",
              "open Erdos64Cage35.TailCatalogue CageWitness.Examples",
              "open _root_.Cage70.Checker.Composition", ""]
    active = list(range(22)) if selected is None else [MASKS.index(mask) for mask in selected]
    for index in active:
        mask = MASKS[index]
        output += [OPTIONS + f"private def quoted{mask} : List Nat × List Nat :=",
                   f"  eval% (mixedData (produceProgram {index}))", ""]
    if selected is None:
        output += [OPTIONS + "def exactProgram (k : Fin 22) : Cert :=", "  match k.val with"]
        for index in active:
            output += [f"  | {index} => fromMixedData 96 quoted{MASKS[index]}"]
        output += ["  | _ => .deadPoint 0", ""]
        checks = marker + after
        assert checks.count("= true := by rfl") == 22
        checks = checks.replace("= true := by rfl", "= true := by decide +kernel")
        output.append(checks)
    else:
        for index in active:
            mask = MASKS[index]
            output += [OPTIONS + f"theorem compactMask{mask} :",
                       f"    checkFrom b c (fromMixedData 96 quoted{mask})",
                       f"      (seed (rep {index}) true) (seed (rep {index}) false) = true := by",
                       "  decide +kernel", f"#print axioms compactMask{mask}", ""]
        output += ["end Cage70.Checker", ""]
    return "\n".join(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--mask", type=int, choices=MASKS, action="append")
    parser.add_argument("--encoding", type=Path, default=HERE.parent / "composition" / "CertificateEncoding.lean")
    parser.add_argument("--mixed", type=Path, default=HERE.parent / "mixed" / "ClassifierMixedData.lean")
    parser.add_argument("--witness", type=Path, default=HERE / "CompactWitness.part")
    args = parser.parse_args()
    if args.mask and len(args.mask) != len(set(args.mask)):
        parser.error("a diagnostic mask was selected twice")
    baseline = args.baseline.read_bytes()
    assert hashlib.sha256(baseline).hexdigest() == "75adc6b2d8c2d28429b85fd24399e247732c910dacf1b9bf474ed2077598fe15"
    result = render(baseline.decode(), args.encoding.read_text(), args.mixed.read_text(),
                    args.witness.read_text(), args.mask).encode()
    if args.mask is None:
        assert len(result) <= 512 * 1024
        assert result.count(b"theorem OMA.solution :") == 1
        assert result.count(b"theorem programMask") == 22
        assert result.count(b"eval% (mixedData (produceProgram ") == 22
    args.output.write_bytes(result)
    print(json.dumps({"mode": "finite_diagnostic" if args.mask else "full_candidate",
                      "masks": args.mask or MASKS, "source_sha256": hashlib.sha256(result).hexdigest(),
                      "source_bytes": len(result), "verified": False,
                      "note": "Source emission alone proves no theorem. Run the unchanged checker separately."}))


if __name__ == "__main__":
    main()
