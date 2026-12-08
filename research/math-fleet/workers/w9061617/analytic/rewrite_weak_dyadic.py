"""Rebuild the zero-free region from the strong estimate and its large-scale case.

Inputs are the verified W843 DensityTail source or the signed H4 component.
Every substitution must occur exactly once in the pinned UTF-8 input.
"""
import argparse
import hashlib
import json
from pathlib import Path

EDITS = json.loads(r'''[["lemma ᾙ {τ:ℝ} (p:4 ≤ τ) {P m:ℕ} (q:1 ≤ P) (j:P ≤ m) (z:m<2*P)\n  (A:(P:ℝ) ≤ 2*τ^10):\n  ‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖^2 ≤ 2000*P*τ^2:=by\n have G:0<τ:=by linarith\n by_cases B:m=P\n ·have k:‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖=1:=by\n   rw[B,Finset.Icc_self,nw,Η]\n  rw[k]\n  have E:(1:ℝ) ≤ P:=by exact_mod_cast q\n  have:(16:ℝ) ≤ τ^2:=(ἢ p).2.2.2.1\n  nlinarith\n rcases ų (P:ℝ) (τ^2) with k | k\n ·exact a34 z G k\n rcases ų (P:ℝ) (τ^3) with C | C\n ·exact a0c p rfl q j z k C\n rcases ų (P:ℝ) (τ^5) with D | D\n ·exact axa p rfl q (by omega) z C D\n ·exact a0e p rfl q j z D A\n",""],["  have J:(t^((5:ℕ)⁻¹:ℝ))^5=t:=ΰ t8.le (by norm_num)\n  have vh:0<t^((5:ℕ)⁻¹:ℝ):=Ἆ t8 _\n  have afh:4 ≤ t^((5:ℕ)⁻¹:ℝ):=by\n   have:(4:ℝ)^5 ≤ (t^((5:ℕ)⁻¹:ℝ))^5:=by rw[J]; norm_num; linarith\n   exact (ὄ (by norm_num) vh.le (by norm_num)).mp this\n",""],["    have hb:=ᾙ afh H B (by omega) (by\n     rw[show (t^((5:ℕ)⁻¹:ℝ))^10=((t^((5:ℕ)⁻¹:ℝ))^5)^2 by ring,J]\n     exact wu)\n    rw[J] at hb\n    exact hb)\n","    simpa only [one_div] using REUSE.weak_dyadic_large ht H B (by omega) abh wu)\n"],["lemma ald {t:ℝ} (K:1024 ≤ t)","lemma ald {t:ℝ} (weak : REUSE.WeakDyadicAt t) (K:1024 ≤ t)"],[" have C:4 ≤ τ:=by\n  have:(4:ℝ)=(1024:ℝ)^((1:ℝ)/5):=by\n   rw[show (1024:ℝ)=4^(5:ℝ) by norm_num, ←  Ε (by norm_num)]; norm_num\n  rw[this,F]\n  exact ϲ (by norm_num) K (by norm_num)\n",""],[" have O:=É.ᾙ C (P:=N+1) (m:=j) (by omega) (by omega) (by omega)\n  (by\n   have V:τ^10=t^2:=by rw[show τ^10=(τ^5)^2 by ring,q]\n   rw[V]; push_cast; nlinarith)\n"," have O : ‖∑ n∈Icc (N+1) j,É.æ (É.Ý (τ^5/(2*Ē)) n)‖^2 ≤ 2000*((N+1:ℕ):ℝ)*τ^2 := by\n  rw [q]\n  exact weak (by omega) (by omega) (by omega) (by push_cast; nlinarith)\n"],["lemma aq6:Ë.𝖜 6 14:=by\n refine ⟨1/10^18,by positivity,10^50,⌈Ù 2000⌉₊,0,λ t _ N N' hN F D ↦ ?_⟩","lemma aq6 (supply : ∃ t₀ : ℝ, ∀ t, t₀ ≤ t → REUSE.WeakDyadicAt t) : Ë.𝖜 6 14:=by\n obtain ⟨t₀,weak⟩ := supply\n refine ⟨1/10^18,by positivity,10^50,⌈Ù 2000⌉₊,t₀,λ t tall N N' hN F D ↦ ?_⟩"],["refine (ald V (by omega) F D).trans ?_","refine (ald (weak t tall) V (by omega) F D).trans ?_"]]''')
OLD_END = "lemma Ì.ao5:È.Ų:=\n Ë.aft (by norm_num) Ì.aq6\nend\n"
HEADER = "import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2\nimport Mathlib\n"
SHA256 = {
    "original": ("d92e00c4eecd6f1b981525db1b72a70c48cda8d664f78fb43aff59578b36aeb0", "c5a70dbf55fc47b0f05dbadd943528be8e54f469aa38af9210f5a35401645332"),
    "signed": ("526e38a3266fa5253bfdbc117401cb16ec8ae1d547143d37415ee58dd6722681", "973dfb98f9993ff95df992357f2717e539b6a8070720459f3fd915d4f320b6da"),
}


def rewrite(data: bytes, mode: str) -> bytes:
    before, after = SHA256[mode]
    if hashlib.sha256(data).hexdigest() != before:
        raise ValueError("Unexpected source hash for " + mode)
    source = data.decode("utf-8")
    signed = mode == "signed"
    prefix = "_root_.W843Replay.Source3.Fleet687.ClassicalPairs" if signed else "_root_.Fleet687.ClassicalPairs"
    for old, replacement in EDITS:
        if source.count(old) != 1:
            raise ValueError("Missing or duplicated source anchor: " + old[:65])
        source = source.replace(old, replacement.replace("REUSE", prefix))
    if "ᾙ" in source or source.count(OLD_END) != 1:
        raise ValueError("Unexpected weak-lemma reference or zero-free-region terminator")
    strong = ("_root_.W843Replay.Source3.É.w843_dyadic_exists "
              "(show _root_.W843Replay.Source3.Expdb.BProcessPrinciple from _root_.W843Replay.Source2.OMA.solution)"
              if signed else "É.w843_dyadic_exists")
    new_end = (f"lemma Ì.ao5:È.Ų:=by\n obtain ⟨K,hK,strong⟩ := {strong}\n"
               f" exact Ë.aft (by norm_num) (Ì.aq6 ({prefix}.weak_dyadic_eventually hK strong))\n")
    if signed:
        if not source.startswith(HEADER):
            raise ValueError("Unexpected signed component imports")
        source = (HEADER + "import W843Replay.WeakDyadicReuse\nimport W843Replay.Component2\n\n"
                  + "namespace W843Replay.Reused\n" + source[len(HEADER):].split(OLD_END)[0] + new_end
                  + "\n#print axioms Ì.ao5\nend\nend Fleet687.ZeroFreeRegion\nend W843Replay.Reused\n")
    else:
        source = source.replace("import CriticalLine\n", "import WeakDyadicReuse\n").replace(OLD_END, new_end + "end\n")
    data = source.encode("utf-8")
    if hashlib.sha256(data).hexdigest() != after:
        raise ValueError("Nonreproducible rewritten source")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=SHA256)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_bytes(rewrite(args.source.read_bytes(), args.mode))
