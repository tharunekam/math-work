import H4FinalNative
import PairMaskRows

/-! Semantic boxes, integer tangent rows, and total positive-difference mass. -/

open Finset

namespace Erdos28.DifferenceRows

open FinsetCollision

theorem count_bound (T : Finset ℕ) (N h : ℕ) (contained : ∀ a ∈ T, a ≤ N) :
    differenceRep T (h : ℤ) ≤ min T.card (N+1-h) := by
  classical
  let P := (T ×ˢ T).filter (fun p : ℕ × ℕ => (p.1 : ℤ)-(p.2 : ℤ)=(h : ℤ))
  have inj : (P : Set (ℕ × ℕ)).InjOn Prod.snd := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have h1 := (Finset.mem_filter.mp hab).2
    have h2 := (Finset.mem_filter.mp hcd).2
    change (a : ℤ)-(b : ℤ)=(h : ℤ) at h1
    change (c : ℤ)-(d : ℤ)=(h : ℤ) at h2
    change b=d at he
    exact Prod.ext (by omega) he
  have inT : (P : Set (ℕ × ℕ)).MapsTo Prod.snd (T : Set ℕ) := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have inRange : (P : Set (ℕ × ℕ)).MapsTo Prod.snd (Finset.range (N+1-h) : Finset ℕ) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hab,he⟩ := Finset.mem_filter.mp hp
    have ha := contained a (Finset.mem_product.mp hab).1
    change (a : ℤ)-(b : ℤ)=(h : ℤ) at he
    exact Finset.mem_range.mpr (by dsimp; omega)
  change P.card ≤ min _ _
  apply le_min (Finset.card_le_card_of_injOn Prod.snd inT inj)
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn Prod.snd inRange inj

theorem square_bound (T : Finset ℕ) (N h : ℕ) (contained : ∀ a ∈ T, a ≤ N) :
    differenceRep T (h : ℤ)^2 ≤ (min T.card (N+1-h))^2 :=
  Nat.pow_le_pow_left (count_bound T N h contained) 2

/-- Every integer tangent is valid, including the interval between consecutive integers. -/
theorem tangent (d j : ℤ) : (2*j+1)*d-d^2 ≤ j*(j+1) := by
  by_cases h : d ≤ j
  · have h1 : 0 ≤ (j-d)*(j+1-d) := mul_nonneg (by omega) (by omega)
    nlinarith only [h1]
  · have h1 : 0 ≤ (d-j)*(d-j-1) := mul_nonneg (by omega) (by omega)
    nlinarith only [h1]

theorem difference_tangent (T : Finset ℕ) (h : ℕ) (j : ℤ) :
    (2*j+1)*(differenceRep T (h : ℤ) : ℤ) - (differenceRep T (h : ℤ) : ℤ)^2 ≤ j*(j+1) :=
  tangent _ _

theorem positive_mass (T : Finset ℕ) (N : ℕ) (contained : ∀ a ∈ T, a ≤ N) :
    (∑ h ∈ Finset.Icc 1 N, (differenceRep T (h : ℤ) : ℤ)) =
      (T.card : ℤ)*((T.card : ℤ)-1)/2 := by
  have hm := difference_kernel T N contained (fun _ => (1:ℤ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
    Nat.cast_mul] at hm
  have h2 : 2*(∑ h ∈ Finset.Icc 1 N, (differenceRep T (h : ℤ) : ℤ)) =
      (T.card : ℤ)*((T.card : ℤ)-1) := by nlinarith only [hm]
  omega

/-- Resolve membership coordinates into the finite sum over actual members. -/
theorem membership_sum (T : Finset ℕ) (N : ℕ) (contained : ∀ a ∈ T, a ≤ N) (f : ℕ → ℤ) :
    (∑ a ∈ Finset.Iic N, f a * PairMask.bit T a) = ∑ a ∈ T, f a := by
  classical
  have eqset : (Finset.Iic N).filter (fun a => a ∈ T) = T := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_Iic]
    exact ⟨And.right,fun ha => ⟨contained a ha,ha⟩⟩
  calc
    _ = ∑ a ∈ (Finset.Iic N).filter (fun a => a ∈ T), f a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ T <;> simp [PairMask.bit,ha]
    _ = _ := by rw [eqset]

end Erdos28.DifferenceRows
