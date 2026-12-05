"""Assemble the exact registered H2 proof or its conditional structural check."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
required = [here/p for p in ["model/SimpleCore.lean", "tails/AdaptiveRows.lean", "model/Phantom.lean", "model/StateModel.lean", "windows/Windows.lean", "windows/Concrete.lean", "windows/Fits.lean", "compact/Traversal.lean", "search/WitnessTable.lean", "compact/Small.lean", "compact/Large.lean"]]
imports = {"import Mathlib.Algebra.Ring.GeomSum", "import Mathlib.Tactic.NormNum.Prime"}
sections = []
for part in required:
    content = part.read_text()
    lines = []
    for line in content.splitlines():
        if line.startswith("import "):
            if line.startswith("import Mathlib.") or line.startswith("import OMAReductions."):
                imports.add(line)
        elif line.strip() == 'set_option maxRecDepth 8000':
            continue
        elif not line.startswith("#print ") and not line.startswith("#check "):
            lines.append(line.replace('by decide : Nat.Prime 193', 'by norm_num : Nat.Prime 193'))
    sections.append("\n".join(lines).strip())

root = """
namespace OMA.W115

theorem h2_of_root_exclusions
    (small : ∀ (I : List ℕ → ℕ → ℕ → ℕ → Prop),
      W115Phantom.Model W115Phantom.smallWindow I → ¬ I [] 1 1 3)
    (large : ∀ (I : List ℕ → ℕ → ℕ → ℕ → Prop),
      W115Phantom.Model W115Phantom.largeWindow I → ¬ I [] 1 1 3) :
    OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H2 := by
  intro n hn huniq hv
  obtain ⟨C, _, _⟩ := exists_simplePart hn huniq hv
  rcases Windows.two_cases C with ha | ha
  · exact small (SimplePart.State C) (C.complete_model (Windows.smallFits C ha)) C.state_start
  · exact large (SimplePart.State C) (C.complete_model (Windows.largeFits C ha)) C.state_start

end OMA.W115
"""
ordered = sorted(imports,key=lambda s:(not s.startswith("import OMAReductions"),s))
header = """/-!
The exceptional prime 65537 in Erdős Problem 1052. This file formalizes a case
of Mason Hargrave's Theorem 5.7 (Zenodo 24713536). The prime-prefix search uses
his successor factorization. A geometric bound for all unvisited primes,
explicit proper divisors, and the Lean kernel certify the finite exclusions.
-/"""
sections.append(root.strip())
sections.append('''theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H2 :=
  OMA.W115.h2_of_root_exclusions
    (fun _ m => W115Phantom.smallImpossible0 m)
    (fun _ m => W115Phantom.largeImpossible0 m)''')
args.output.write_text("\n".join(ordered)+"\n\n"+header+"\n\n"+"\n\n".join(sections)+"\n")
