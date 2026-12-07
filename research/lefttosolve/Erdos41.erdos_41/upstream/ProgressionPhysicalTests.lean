module

public import DisplacedPhysicalMass
public import ProgressionWindowUpstream

/-! Simultaneous finite counting deficits for arbitrary tests inside a progression. -/

@[expose] public section
namespace Erdos41.ProgressionPhysicalTests
open Set

/-- A single endpoint works for every subset of its ambient progression.
The test can depend on the set A and on the endpoint. -/
theorem dense_tests (A : Set ℕ) (B : NtupleCondition A 3) (t q m : ℕ)
    (step : 0<q) (large : 64*17769884893≤m) :
    ∃j, m<j ∧ j+m≤3993*m ∧ ∀ S : Set ℕ, S⊆Icc 1 ((j+m)^3) →
      (A ∩ ((fun x => t+q*x) '' S)).ncard < j := by
  let f (x : ℕ) := t+q*x
  obtain ⟨j, lo, hi, short⟩ := DisplacedPhysicalUpstream.headroom
    (f ⁻¹' A) (ProgressionWindow.affine_preimage A 3 t q step B) m large
  refine ⟨j, lo, hi, ?_⟩
  intro S inside
  have cover : A ∩ (f '' S) ⊆ A ∩ (f '' Icc 1 ((j+m)^3)) := by
    rintro x ⟨ax, y, sy, rfl⟩
    exact ⟨ax, y, inside sy, rfl⟩
  have count := Set.ncard_le_ncard cover
    (((Set.finite_Icc 1 ((j+m)^3)).image f).subset Set.inter_subset_right)
  have full := ProgressionWindow.progression_count A t q ((j+m)^3) step
  exact count.trans_lt (full.trans_lt short)

/-- Relative formulation. Every test occupying the indicated fraction
of the ambient coordinate interval shares the same strict cubic deficit. -/
theorem uniform_fraction (A : Set ℕ) (B : NtupleCondition A 3) (t q m : ℕ)
    (step : 0<q) (large : 64*17769884893≤m) :
    ∃j, m<j ∧ j+m≤3993*m ∧ ∀ S : Set ℕ, S⊆Icc 1 ((j+m)^3) →
      7985^3*(j+m)^3 ≤ 7986^3*S.ncard →
      (7985*(A ∩ ((fun x => t+q*x) '' S)).ncard)^3 < 7984^3*S.ncard := by
  obtain ⟨j, lo, hi, tests⟩ := dense_tests A B t q m step large
  refine ⟨j, lo, hi, ?_⟩
  intro S inside fraction
  let c := (A ∩ ((fun x => t+q*x) '' S)).ncard
  have below : c<j := tests S inside
  have ratio : 3993*c < 3992*(j+m) := by omega
  have cube := Nat.pow_lt_pow_left ratio (by decide : 3 ≠ (0:Nat))
  rw [Nat.mul_pow, Nat.mul_pow] at cube
  change (7985*c)^3 < 7984^3*S.ncard
  rw [Nat.mul_pow]
  norm_num at cube fraction ⊢
  omega

/-- A square of shifts and lengths. Every origin shift s≤2m³ and
every one of 2m³+1 consecutive lengths T obeys the same bound. -/
theorem origin_length_square (A : Set ℕ) (B : NtupleCondition A 3) (t q m : ℕ)
    (step : 0<q) (large : 64*17769884893≤m) :
    ∃j, m<j ∧ j+m≤3993*m ∧ ∀ s T : ℕ, s≤2*m^3 →
      (j+m/2)^3≤T → T≤(j+m/2)^3+2*m^3 →
      (8001*(A ∩ ((fun x => t+q*x) '' Ioc s (s+T))).ncard)^3 < 8000^3*T := by
  obtain ⟨j, lo, hi, tests⟩ := dense_tests A B t q m step large
  refine ⟨j, lo, hi, ?_⟩
  intro s T start low high
  have width := DisplacedPhysicalMass.width j m (by omega)
  have cover : Ioc s (s+T) ⊆ Icc 1 ((j+m)^3) := by
    intro x h
    obtain ⟨lower, upper⟩ := h
    exact ⟨by omega, by omega⟩
  have below := tests (Ioc s (s+T)) cover
  have ratio : 8001*(A ∩ ((fun x => t+q*x) '' Ioc s (s+T))).ncard <
      8000*(j+m/2) := by omega
  have cube := Nat.pow_lt_pow_left ratio (by decide : 3 ≠ (0:Nat))
  rw [Nat.mul_pow 8000 (j+m/2)] at cube
  exact Nat.lt_of_lt_of_le cube (Nat.mul_le_mul_left _ low)

end Erdos41.ProgressionPhysicalTests
#print axioms Erdos41.ProgressionPhysicalTests.dense_tests
#print axioms Erdos41.ProgressionPhysicalTests.uniform_fraction
#print axioms Erdos41.ProgressionPhysicalTests.origin_length_square
