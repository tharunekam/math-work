"""Pack W50's seven-point argument for the exact three-distance reduction child."""
import argparse
import re
from pathlib import Path

TARGET = "erdos-132.R1.H1.R2.H3.R1.H1"
REDUCTION = "R_erdos_132_R1_H1_R2_H3_R1"
DEFAULT_INPUT = Path("w50/research/math-fleet/workers/w50/runs/20261204-erdos132")
DEFAULT_OUTPUT = Path("build/submission/proofs") / f"{TARGET}.lean"
IMPORT = re.compile(r"^(?:public )?import (\S+)\s*$", re.M)
DECL = re.compile(r"^(?:(?:private|noncomputable|protected) )*(?:theorem|lemma|def|abbrev|inductive|instance|structure)\b")
SET_OPTION = re.compile(r"^set_option (maxRecDepth|maxHeartbeats) (\d+)( in)?$")


def replace_once(source, old, new):
    count = source.count(old)
    if count != 1:
        raise ValueError(f"Expected one occurrence of {old[:75]!r}, got {count}")
    return source.replace(old, new)


def between(source, start, end, replacement):
    left = source.index(start)
    right = source.index(end, left + len(start))
    return source[:left] + replacement + source[right:]


def specialize(name, source):
    if name == "SevenFrequency":
        source = replace_once(source, "import SixMain\nimport AllDiameter\nimport FrequencyBudget",
                              "import DiameterCount")
        source = between(source, "/-- The six-site geometric", "/-- A seven-site counterexample", "")
        source = replace_once(source, "    (hr : (rareDistances A).card<2) :",
                              "    (hthree : (A.offDiag.image (fun p => dist p.1 p.2)).card = 3)\n"
                              "    (hr : (rareDistances A).card<2) :")
        source = between(source, "  have cardUpper :", "  obtain ⟨c,hc,e,he,hce⟩", """  let F := D.erase d
  have cardFexact : F.card = 2 := by
    change (D.erase d).card = 2
    rw [card_erase_of_mem hd]
    change D.card = 3 at hthree
    omega
  have cardF : F.card ≤ 2 := cardFexact.le
  have twoF : 1 < F.card := by omega
""")
        source = source.replace("Erdos132.CollinearRare.realized_pos",
                                f"OMA.{REDUCTION}.one_le_pairMultiplicity")
    elif name == "SevenEdgeBridge":
        source = replace_once(source, "import FrequencyBudget\n", "")
    elif name == "FiveColors":
        # Only the four-point Gram classification is used by the seven-point case.
        source = between(source, "@[expose] def quadShape", "end Erdos132.FiveColors", "")
    elif name == "SevenMain":
        source = replace_once(source, "theorem two_rare_of_card_seven (A : Finset Plane) (hn : A.card=7) :",
                              "theorem two_rare_of_card_seven (A : Finset Plane) (hn : A.card=7)\n"
                              "    (hthree : (A.offDiag.image (fun p => dist p.1 p.2)).card = 3) :")
        source = replace_once(source, "SevenFrequency.seven_failure_spectrum A hn fail",
                              "SevenFrequency.seven_failure_spectrum A hn hthree fail")
    if "(config := { decide := true })" in source:
        # These finite chart proofs only compare numeric labels in Fin 4.
        # Provide ordinary kernel-proved local simp lemmas for those comparisons.
        marker = "namespace Erdos132.Seven"
        facts = "\n".join(
            f"@[local simp] private theorem {name}_label_{i}_ne_{j} : "
            f"({i} : Fin 4) ≠ {j} := by decide"
            for i in range(4) for j in range(4) if i != j
        )
        source = replace_once(source, marker + "\n", marker + "\n\n" + facts + "\n")
        source = source.replace(" (config := { decide := true })", "")
    return source


def single_file_body(name, source):
    # File-local attributes and options can be dropped or scoped once all bodies are in one module.
    options = {}
    body = []
    for line in source.splitlines():
        if line in {"module", "public section"} or IMPORT.fullmatch(line) or line.startswith("#print axioms "):
            continue
        match = SET_OPTION.fullmatch(line)
        if match and match[3] is None:
            options[match[1]] = match[2]
            continue
        line = line.replace("@[expose] ", "").replace("/--", "/-")
        if DECL.match(line):
            for key, value in options.items():
                body.append(f"set_option {key} {value} in")
        body.append(line)
    return f"-- {name}\nsection\n" + "\n".join(body).strip() + "\nend\n"


WRAPPER = r"""
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- On seven points with three realized distances, two rare distances leave at most
one realized distance with eight or more unordered pairs. -/
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1.H1 := by
  classical
  intro A hseven hthree
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  have hrare := Erdos132.Seven.two_rare_of_card_seven A hseven hthree
  have hsub : rareDistances A ⊆ D := Finset.filter_subset _ _
  have hbig : D.filter (fun d => 8 ≤ pairMultiplicity A d) ⊆ D \ rareDistances A := by
    intro d hd
    obtain ⟨hdD, hlarge⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_sdiff.mpr ⟨hdD, ?_⟩
    intro hdrare
    have hsmall : pairMultiplicity A d ≤ A.card := (Finset.mem_filter.mp hdrare).2.2
    omega
  have hcount := Finset.card_le_card hbig
  rw [Finset.card_sdiff_of_subset hsub] at hcount
  change D.card = 3 at hthree
  change (D.filter (fun d => 8 ≤ pairMultiplicity A d)).card ≤ 1
  omega
"""


def pack(root, output):
    paths = {path.stem: path for path in sorted(root.rglob("*.lean"))}
    visited = set()
    bodies = []
    mathlib = set()

    def add(name):
        if name in visited:
            return
        visited.add(name)
        source = specialize(name, paths[name].read_text())
        for dep in IMPORT.findall(source):
            if dep in paths:
                add(dep)
            elif dep.startswith("Mathlib."):
                mathlib.add(dep)
            elif dep != "OMAStatements.S_erdos_132":
                raise ValueError(f"unavailable module {dep} from {name}")
        bodies.append(single_file_body(name, source))

    add("SevenMain")
    imports = [f"import OMAReductions.{REDUCTION}"] + [f"import {name}" for name in sorted(mathlib)]
    result = "\n".join(imports) + "\n\n" + "\n".join(bodies) + WRAPPER
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(result)
    print(f"{output}: {len(bodies)} source modules, {len(result.encode('utf-8'))} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=DEFAULT_INPUT)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    a = parser.parse_args()
    pack(a.source, a.output)
