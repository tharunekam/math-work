import Mathlib

/-! Seven integer planar points witnessing sharpness of the cap-free eight-point theorem. -/

namespace EightPentagon.SharpSeven

def y (i : Fin 7) : ℤ := ![0, -4, -3, -1, -4, -1, 0] i

def det (i j k : Fin 7) : ℤ :=
  ((j.val : ℤ) - i.val) * (y k - y i) - ((k.val : ℤ) - i.val) * (y j - y i)

def o (i j k : Fin 7) : Bool := decide (0 < det i j k)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem general_position : ∀ i j k : Fin 7, i < j → j < k → det i j k ≠ 0 := by decide

theorem packets : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    (o a b c = o a b d ∧ o a b d = o a c d) ∨
    (o a b c = o a b d ∧ o a c d = o b c d) ∨
    (o a b d = o a c d ∧ o a c d = o b c d) := by decide

private theorem four_checked : ∀ D ∈ (Finset.univ : Finset (Fin 7)).powerset, D.card = 4 →
    ∃ i ∈ D, ∃ j ∈ D, ∃ k ∈ D, i < j ∧ j < k ∧ o i j k = true := by decide

theorem no_four_cap : ¬ ∃ D : Finset (Fin 7), D.card = 4 ∧
    ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → o i j k = false := by
  rintro ⟨D, hD, hcap⟩
  obtain ⟨i, hi, j, hj, k, hk, hij, hjk, h⟩ :=
    four_checked D (Finset.mem_powerset.mpr (Finset.subset_univ D)) hD
  exact Bool.noConfusion (h.symm.trans (hcap i hi j hj k hk hij hjk))

private theorem five_checked : ∀ S ∈ (Finset.univ : Finset (Fin 7)).powerset, S.card = 5 →
    ∃ j ∈ S, (∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ o i j k = false) ∧
      (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ o a j c = true) := by decide

theorem no_five_cup : ¬ ∃ S : Finset (Fin 7), S.card = 5 ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → o i j k = true := by
  rintro ⟨S, hS, hcup⟩
  obtain ⟨j, hj, ⟨i, hi, k, hk, hij, hjk, h⟩, _⟩ :=
    five_checked S (Finset.mem_powerset.mpr (Finset.subset_univ S)) hS
  exact Bool.noConfusion (h.symm.trans (hcup i hi j hj k hk hij hjk))

theorem no_chord_pentagon : ¬ ∃ S : Finset (Fin 7), S.card = 5 ∧ ∀ j ∈ S,
    ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ o i j k = false) ∧
      (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ o a j c = true)) := by
  rintro ⟨S, hS, homogeneous⟩
  obtain ⟨j, hj, mixed⟩ :=
    five_checked S (Finset.mem_powerset.mpr (Finset.subset_univ S)) hS
  exact homogeneous j hj mixed

#print axioms general_position
#print axioms packets
#print axioms no_four_cap
#print axioms no_five_cup
#print axioms no_chord_pentagon

end EightPentagon.SharpSeven
