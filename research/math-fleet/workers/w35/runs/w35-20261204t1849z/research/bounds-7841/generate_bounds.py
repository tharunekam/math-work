"""Write the two exact abundance refinements for q7841.

The master proof is copied from its pinned ancestor and changed only in the
five-adic leaf count, as recorded in the generated source header.
"""
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
source = (BASE / "ancestors/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean").read_text()
start = source.index("theorem master5 ")
end = source.index("theorem step_ge ", start)
master = source[start:end]
master = master.replace("theorem master5 ", "theorem w35_master5_even ", 1)
needle = "    (β : ℕ → ℚ)\n"
assert master.count(needle) == 1
master = master.replace(needle, "    (hN5 : 5 ∣ 2 ^ m + 1)\n" + needle, 1)
master = master.replace("(4 - c5)", "(3 - c5)")
master = master.replace(".card ≤ 4 := by", ".card ≤ 3 := by", 1)
old = "    apply budget5 hP hP5 E (Finset.union_subset hIP hZsub)\n"
new = "    apply budget_kernel5 hP hP5 E (Finset.union_subset hIP hZsub)\n"
assert old in master
master = master.replace(old, new, 1)
old = """    have h55 : 5 ≤ c5 + ((L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1)).card := by omega
    exact (Nat.pow_dvd_pow 5 h55).trans (by rw [pow_add]; exact mul_dvd_mul hc5 hZd)
"""
new = """    have h55 : 5 ≤ 1 + (c5 + ((L.filter (fun q => q ∉ I)).filter (fun q => 5 ∣ q + 1)).card) := by omega
    apply (Nat.pow_dvd_pow 5 h55).trans
    rw [pow_add, pow_one, pow_add]
    exact mul_dvd_mul hN5 (mul_dvd_mul hc5 hZd)
"""
assert old in master
master = master.replace(old, new, 1)
assert "(4 - c5)" not in master

fin = source[source.index("theorem fin5 "):source.index("set_option maxHeartbeats 1000000 in\ntheorem node_12")]
fin = fin.replace("theorem fin5 ", "theorem w35_fin32 ", 1)
fin = fin.replace("13", "32").replace("8192", "4294967296")

header = """import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Candidate abundance refinements for the q=7841 case.

The weighted lower inequality retains K'/K from the exact balance equation.
The upper inequality is the pinned master5 proof with one additional factor
of 5 already supplied by 2^m+1; budget_kernel5 then leaves 3-c5 possible
five-bearing leaves. No source from the pinned ancestor is modified.
-/

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem w35_weighted_abund {m K K' : ℕ} {P A : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK' : 0 < K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p) (hA : A ⊆ P) :
    K' * ∏ p ∈ A, (p + 1) < 2 * K * ∏ p ∈ A, p := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  rw [← Finset.prod_sdiff hA, ← Finset.prod_sdiff hA (f := fun p => p)] at E
  have hle : ∏ p ∈ P \\ A, p ≤ ∏ p ∈ P \\ A, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYD : 0 < ∏ p ∈ P \\ A, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  by_contra hcon
  rw [not_lt] at hcon
  have hXA : 0 < ∏ p ∈ A, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have h1 : 2 ^ (m + 1) * K * ((∏ p ∈ P \\ A, p) * ∏ p ∈ A, p) ≤
      2 ^ m * K' * ((∏ p ∈ P \\ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by
    rw [pow_succ]
    calc
      2 ^ m * 2 * K * ((∏ p ∈ P \\ A, p) * ∏ p ∈ A, p) =
          2 ^ m * (∏ p ∈ P \\ A, p) * (2 * K * ∏ p ∈ A, p) := by ring
      _ ≤ 2 ^ m * (∏ p ∈ P \\ A, p) * (K' * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_left _ hcon
      _ ≤ 2 ^ m * (∏ p ∈ P \\ A, (p + 1)) * (K' * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = 2 ^ m * K' * ((∏ p ∈ P \\ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by ring
  have h2 : 2 ^ m * K' * ((∏ p ∈ P \\ A, (p + 1)) * ∏ p ∈ A, (p + 1)) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \\ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hK')
      (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

set_option maxHeartbeats 4000000 in
"""
tail = """theorem w35_q7841_five_and_lower {m : ℕ}
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1) :
    5 ∣ 2 ^ m + 1 ∧ 32 ≤ m := by
  constructor
  · exact (show 5 ∣ 2 ^ (2 * 7841) + 1 from by decide +kernel).trans hd
  · have hdle : 2 ^ (2 * 7841) + 1 ≤ 2 ^ m + 1 :=
      Nat.le_of_dvd (by positivity) hd
    have hlarge : 2 ^ 32 ≤ 2 ^ (2 * 7841) :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    by_contra hlt
    have hsmall : 2 ^ m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 32 ≤ (2 : ℕ) ^ 31 := le_trans hlarge (le_trans (by omega) hsmall)
    norm_num at this

end OMA.W35
"""
(BASE / "Chain7841Bounds.lean").write_text(header + master + fin + tail)
print(BASE / "Chain7841Bounds.lean")
