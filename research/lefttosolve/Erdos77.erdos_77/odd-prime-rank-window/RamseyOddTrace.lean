import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

namespace RamseyPrimeWindow

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- On an isotropic coset, two vectors of equal norm have that value as their pairing. -/
theorem pairing_of_isotropic_difference [NeZero (2 : F)]
    (B : LinearMap.BilinForm F V) (hs : B.IsSymm) (x y : V)
    (hn : B y y = B x x) (hi : B (x-y) (x-y) = 0) : B x y = B x x := by
  simp only [B.sub_left, B.sub_right, hs.eq y x, hn] at hi
  have hmul : (2 : F) * (B x y - B x x) = 0 := by linear_combination -hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (NeZero.ne (2 : F)))

/-- For equal-weight Boolean traces from one isotropic coset, their half-Hamming
distance in the field is the off-diagonal adjacency bit minus their common diagonal. -/
theorem half_distance_eq_entry_sub_diag [NeZero (2 : F)] {ι : Type*} [DecidableEq ι]
    (B : LinearMap.BilinForm F V) (hs : B.IsSymm) (L : Submodule F V)
    (hL : ∀ z ∈ L, B z z = 0) (x y : V) (hxy : x-y ∈ L)
    (X Y : Finset ι) (hw : X.card = Y.card) (α e c : F)
    (both : e = -((X ∩ Y).card : F) + c + B x y)
    (dx : α = -(X.card : F) + c + B x x)
    (dy : α = -(Y.card : F) + c + B y y) :
    ((X \ Y).card : F) = e-α := by
  have dy' : α = -(X.card : F) + c + B y y := by simpa only [← hw] using dy
  have hn : B y y = B x x := by linear_combination dx - dy'
  have hp := pairing_of_isotropic_difference B hs x y hn (hL _ hxy)
  rw [hp] at both
  have hc := congrArg (fun n : ℕ => (n : F)) (Finset.card_sdiff_add_card_inter X Y)
  simp only [Nat.cast_add] at hc
  linear_combination hc - both + dx

/-- Only the two residues given by the binary off-diagonal value occur. -/
theorem half_distance_two_values (δ : ℕ) (α e : F) (h : (δ : F) = e-α)
    (he : e=0 ∨ e=1) : (δ : F) = -α ∨ (δ : F) = 1-α := by
  rcases he with h0 | h1
  · exact Or.inl (by simpa only [h0, zero_sub] using h)
  · exact Or.inr (by simpa only [h1] using h)

/-- An identical trace in the same part forces the edge bit to equal the common diagonal. -/
theorem entry_eq_diag_of_repeated_trace {ι : Type*} [DecidableEq ι] (X : Finset ι)
    (α e : F) (h : ((X \ X).card : F) = e-α) : e=α := by
  have hz : (0 : F) = e-α := by simpa only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero] using h
  exact sub_eq_zero.mp hz.symm

end RamseyPrimeWindow

#print axioms RamseyPrimeWindow.pairing_of_isotropic_difference
#print axioms RamseyPrimeWindow.half_distance_eq_entry_sub_diag
#print axioms RamseyPrimeWindow.half_distance_two_values
#print axioms RamseyPrimeWindow.entry_eq_diag_of_repeated_trace
