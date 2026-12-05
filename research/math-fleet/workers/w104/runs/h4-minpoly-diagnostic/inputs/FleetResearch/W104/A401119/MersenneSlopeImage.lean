module
public import FleetResearch.W104.A401119.MersenneSlopes

@[expose] public section
namespace A401119.MersenneSlopeImage
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {m : ℕ} [NeZero m]
def slope (a : Fin m → K) (u : Kˣ) : K := ∑ i, a i*(u:K)^(2^i.val-1)

omit [Fintype K] [DecidableEq K] [NeZero m] in
theorem slope_times_tag (a : Fin m → K) (u : Kˣ) :
    slope a u*(u:K)=∑ i, a i*(u:K)^(2^i.val) := by
  unfold slope
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]

theorem slope_sum_zero (hc : Fintype.card K=2^m) (a : Fin m → K) (ha : a 0=0) :
    (∑ u : Kˣ, slope a u) = 0 := by
  classical
  unfold slope
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.mul_sum]
  by_cases h : i=0
  · simp [h,ha]
  · have hv : i.val≠0 := by intro hv; apply h; exact Fin.ext (by simpa using hv)
    have hpos := Nat.one_lt_two_pow hv
    have hlt : 2^i.val < 2^m := Nat.pow_lt_pow_right (by decide) i.isLt
    rw [FiniteField.sum_pow_units, if_neg, mul_zero]
    intro hd
    have := Nat.le_of_dvd (by omega : 0<2^i.val-1) hd
    omega

theorem slope_hits_units (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    (a : Fin m → K) (ha : a 0=0) (h : Function.Injective (slope a)) (y : Kˣ) :
    ∃ u : Kˣ, slope a u=(y:K) := by
  classical
  have hn (u : Kˣ) : slope a u ≠ 0 := by
    have hh := A401119.MersenneSlopes.omitted_value hq _ h u
    rwa [slope_sum_zero hc a ha, neg_zero] at hh
  let f (u : Kˣ) := Units.mk0 (slope a u) (hn u)
  have hi : Function.Injective f := by
    intro u v hh
    exact h (congrArg Units.val hh)
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp hi) y
  exact ⟨u,congrArg Units.val hu⟩

#print axioms slope_times_tag
#print axioms slope_sum_zero
#print axioms slope_hits_units
end A401119.MersenneSlopeImage
