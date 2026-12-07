module

public import CountingWindowFiniteUpstream
public import DisplacedPhysicalWindow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Consecutive original counting ratios on an explicit moving physical window. -/

@[expose] public section
namespace Erdos41.DisplacedPhysicalUpstream
open Set

/-- Every original B₃ set, finite or infinite, has a finite physical
shortfall at a shifted cube in every sufficiently large rank window. -/
theorem headroom (A : Set ℕ) (B : NtupleCondition A 3) (m : ℕ)
    (large : 64*17769884893 ≤ m) :
    ∃ j, m < j ∧ j+m ≤ 3993*m ∧ (A ∩ Icc 1 ((j+m)^3)).ncard < j := by
  have raw (a : ℕ → ℕ)
      (inj : ∀i j, m<i → i≤3992*m → m<j → j≤3992*m → a i=a j → i=j)
      (unique : ListTripleBridge.Unique (fun x => ∃i, m<i ∧ i≤3992*m ∧ a i=x)) :
      ∃j, m<j ∧ j≤3992*m ∧ (j+m)^3<a j := by
    obtain ⟨j, lo, hi, price⟩ := DisplacedPhysicalWindow.headroom a m large inj unique
    exact ⟨j, lo, by omega, price⟩
  obtain ⟨j, lo, hi, short⟩ := PrefixSearch.counting_of_window_all m (3992*m)
    (by omega) (fun j => (j+m)^3) raw A B
  exact ⟨j, lo, by omega, short⟩

/-- Every physical integer in the same interval satisfies the stated
below-one inequality for the original positive counting function. -/
theorem integer_window (A : Set ℕ) (B : NtupleCondition A 3) (m : ℕ)
    (large : 64*17769884893 ≤ m) :
    ∃ j, m < j ∧ j+m ≤ 3993*m ∧ ∀ T, (j+m/2)^3 ≤ T → T ≤ (j+m)^3 →
      (8001*(A ∩ Icc 1 T).ncard)^3 < 8000^3*T := by
  obtain ⟨j, lo, hi, short⟩ := headroom A B m large
  refine ⟨j, lo, hi, ?_⟩
  intro T low high
  have cover : A ∩ Icc 1 T ⊆ A ∩ Icc 1 ((j+m)^3) := by
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans high⟩
  have smaller := Set.ncard_le_ncard cover ((Set.finite_Icc 1 ((j+m)^3)).subset
    Set.inter_subset_right)
  have ratio : 8001*(A ∩ Icc 1 T).ncard < 8000*(j+m/2) := by omega
  have cube := Nat.pow_lt_pow_left ratio (by decide : (3:Nat) ≠ 0)
  rw [Nat.mul_pow 8000 (j+m/2)] at cube
  exact Nat.lt_of_lt_of_le cube (Nat.mul_le_mul_left _ low)

private theorem normalized (c T : ℕ) (strict : (8001*c)^3 < 8000^3*T) :
    (c:ℝ)/(T:ℝ)^(1/3:ℝ) < (8000/8001:ℝ) := by
  have positive : 0 < T := by
    by_contra! empty
    have z : T=0 := by omega
    simp [z] at strict
  have positiveRoot : 0 < (T:ℝ)^(1/3:ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast positive) _
  have restore : ((T:ℝ)^(1/3:ℝ))^3 = (T:ℝ) := by
    simpa only [one_div] using
      (Real.rpow_inv_natCast_pow (x:=(T:ℝ)) (n:=3) (by positivity) (by decide))
  have cube : (8001*(c:ℝ))^3 < (8000*((T:ℝ)^(1/3:ℝ)))^3 := calc
    (8001*(c:ℝ))^3 < (8000:ℝ)^3*(T:ℝ) := by exact_mod_cast strict
    _ = (8000*((T:ℝ)^(1/3:ℝ)))^3 := by rw [mul_pow, restore]
  have root (x : ℝ) (hx : 0 ≤ x) : (x^3)^(1/3:ℝ)=x := by
    simpa only [one_div] using
      (Real.pow_rpow_inv_natCast (x:=x) (n:=3) hx (by decide))
  have compare := Real.rpow_lt_rpow (by positivity : 0 ≤ (8001*(c:ℝ))^3)
    cube (by norm_num : (0:ℝ) < 1/3)
  rw [root _ (by positivity), root _ (by positivity)] at compare
  apply (div_lt_iff₀ positiveRoot).mpr
  linarith

/-- The real normalization is literally the one in the original Erdős
problem. A single rank j works for every integer T in its entire window. -/
theorem real_window (A : Set ℕ) (B : NtupleCondition A 3) (m : ℕ)
    (large : 64*17769884893 ≤ m) :
    ∃ j, m < j ∧ j+m ≤ 3993*m ∧ ∀ T, (j+m/2)^3 ≤ T → T ≤ (j+m)^3 →
      ((A ∩ Icc 1 T).ncard:ℝ)/(T:ℝ)^(1/3:ℝ) < (8000/8001:ℝ) := by
  obtain ⟨j, lo, hi, window⟩ := integer_window A B m large
  exact ⟨j, lo, hi, fun T low high => normalized _ T (window T low high)⟩

end Erdos41.DisplacedPhysicalUpstream
#print axioms Erdos41.DisplacedPhysicalUpstream.headroom
#print axioms Erdos41.DisplacedPhysicalUpstream.integer_window
#print axioms Erdos41.DisplacedPhysicalUpstream.real_window
