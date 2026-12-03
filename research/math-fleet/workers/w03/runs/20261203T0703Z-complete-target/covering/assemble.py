"""Assemble the verified components as a canonical one-file leaf submission."""
from pathlib import Path
import hashlib

root = Path(__file__).resolve().parent
components = ["Arithmetic", "Digit", "CRT", "Labels", "Terminal", "Cover"]
imports = ["import OMAReductions.R_Erdos7_erdos_7_R3"]
parts = []
for name in components:
    source = (root / (name + ".lean")).read_text()
    part = []
    for line in source.splitlines():
        if line.startswith("import "):
            if line.startswith("import Mathlib.") and line not in imports:
                imports.append(line)
        else:
            part.append(line)
    parts.append("\n".join(part).strip())
doc = """/-!
Theorem 3.2 of Harrington, Sun and Wong, *Covering systems with odd moduli*
(https://arxiv.org/abs/2104.00602), constructs an odd covering from the fiber
families in this reduction step. We use the first nonzero base-p digit up to
a finite cutoff and a fresh prime for the remaining integers. The construction
assigns one residue to each modulus using its unique p-free core.
-/"""
target = """theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H4 := by
  intro p fiber
  obtain ⟨B, L, hp, hp3, hb, hl, cover, ub, ul⟩ := fiber
  exact OMA.Covering.finiteCover B L hp hp3 hb hl cover ub ul"""
text = "\n\n".join(["\n".join(imports),doc,*parts,target]) + "\n"
assert not any(t in text for t in ["sorry", "admit", "native_decide"])
d = root / "proofs"
d.mkdir(exist_ok=True)
p = d / "Erdos7.erdos_7.R3.H4.lean"
p.write_text(text)
print(p, len(text.encode()), hashlib.sha256(text.encode()).hexdigest())
