import NearDifference
import Mathlib.Tactic.Linarith

namespace A154258.CommonPattern

def value {ι : Type*} (s t : ι → Nat) (j : ι) : Nat := Nat.fib (s j) + Nat.fib (t j)^2

/-- A whole cluster near a large maximal square lies over that square and the Fibonacci offsets. -/
theorem at_max_square {ι : Type*} (s t : ι → Nat) (c : ι) (K B : Nat)
    (hK : 6 ≤ K) (hB : B < Nat.fib (K-3)) (high : K < t c)
    (hs : ∀ j, 2 ≤ s j) (ht : ∀ j, 2 ≤ t j) (maximal : ∀ j, t j ≤ t c)
    (close : ∀ j k, value s t j ≤ value s t k + B) :
    ∀ j, value s t j = Nat.fib (t c)^2 ∨
      ∃ i ≥ 2, value s t j = Nat.fib (t c)^2 + Nat.fib i := by
  let u := t c - 6
  have eq : t c = u+6 := by dsimp [u]; omega
  have pos : 1 ≤ u := by omega
  have near : B < Nat.fib (u+2) := lt_of_lt_of_le hB (Nat.fib_mono (by omega))
  intro j
  by_cases equal : t j = t c
  · exact Or.inr ⟨s j,hs j,by simp only [value,equal,Nat.add_comm]⟩
  by_cases same : value s t j = value s t c
  · exact Or.inr ⟨s c,hs c,by rw [same]; exact Nat.add_comm _ _⟩
  have one := close c j
  have two := close j c
  simp only [value,eq] at one two
  have alt := A154258.ShiftDifference.near_large u (s c) (t j) (s j) pos (hs c)
    (ht j) (hs j) (by have A := maximal j; omega) (by omega) (by omega)
  simp only [value,eq] at same ⊢
  rcases alt with zero | shift
  · exact False.elim (same zero.symm)
  · exact Or.inl (by omega)

/-- Exact three-way reduction for any family whose maximal coordinate indices are attained. -/
theorem joint_reduction {ι : Type*} (s t : ι → Nat) (row col : ι) (K B : Nat)
    (hK : 6 ≤ K) (hB : B < Nat.fib (K-3))
    (hs : ∀ j, 2 ≤ s j) (ht : ∀ j, 2 ≤ t j)
    (maxRow : ∀ j, s j ≤ s row) (maxCol : ∀ j, t j ≤ t col)
    (close : ∀ j k, value s t j ≤ value s t k + B) :
    (∃ b, ∀ j, value s t j = b ∨ ∃ i ≥ 2, value s t j = b + Nat.fib i) ∨
    (∃ b, ∀ j, ∃ i ≥ 2, value s t j = b + Nat.fib i ^ 2) ∨
    (∀ j, s j ≤ 2*K ∧ t j ≤ K) := by
  by_cases high : K < t col
  · exact Or.inl ⟨_,at_max_square s t col K B hK hB high hs ht maxCol close⟩
  right
  by_cases common : ∀ j, s j = s row
  · left
    exact ⟨Nat.fib (s row),fun j => ⟨t j,ht j,by simp only [value,common j]⟩⟩
  right
  push_neg at common
  obtain ⟨j,diff⟩ := common
  have sr := hs row
  have js := maxRow j
  have fibRec : Nat.fib (s row) = Nat.fib (s row-2) + Nat.fib (s row-2+1) := by
    simpa only [show s row-2+2=s row by omega] using (Nat.fib_add_two (n := s row-2))
  have prev : Nat.fib (s j) ≤ Nat.fib (s row-2+1) := Nat.fib_mono (by omega)
  have tcap (l : ι) : t l ≤ K := le_trans (maxCol l) (by omega)
  have sqcap := Nat.pow_le_pow_left (Nat.fib_mono (tcap j)) 2
  have cl := close row j
  simp only [value] at cl
  have linear : Nat.fib (s row-2) ≤ Nat.fib K ^ 2 + B := by omega
  have period : Nat.fib (2*K-1) = Nat.fib K ^ 2 + Nat.fib (K-1)^2 := by
    simpa only [show 2*(K-1)+1=2*K-1 by omega,show K-1+1=K by omega] using
      Nat.fib_two_mul_add_one (K-1)
  have positive : 0 < Nat.fib (K-1) := Nat.fib_pos.mpr (by omega)
  have sq : Nat.fib (K-1) ≤ Nat.fib (K-1)^2 := by nlinarith
  have prevK : Nat.fib (K-3) ≤ Nat.fib (K-1) := Nat.fib_mono (by omega)
  have bound : s row ≤ 2*K := by
    by_contra! large
    have monotone : Nat.fib (2*K-1) ≤ Nat.fib (s row-2) := Nat.fib_mono (by omega)
    omega
  exact fun l => ⟨(maxRow l).trans bound,tcap l⟩

end A154258.CommonPattern

#print axioms A154258.CommonPattern.at_max_square
#print axioms A154258.CommonPattern.joint_reduction
