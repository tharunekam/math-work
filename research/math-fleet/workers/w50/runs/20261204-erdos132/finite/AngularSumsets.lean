import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos132.AngularSumsets

open Finset
open scoped Classical Pointwise
open Real

theorem pluennecke {G : Type*} [AddCommGroup G] [DecidableEq G] (U : Finset G)
    (nonempty : U.Nonempty) (Q : ℚ≥0) (small : ((U-U).card : ℚ≥0) ≤ Q*U.card) :
    ((2 • U-U).card : ℚ≥0) ≤ Q^3*U.card := by
  have pos : 0<(U.card : ℚ≥0) := by exact_mod_cast (Finset.card_pos.mpr nonempty)
  have ratio : ((U-U).card : ℚ≥0)/U.card ≤ Q :=
    (div_le_iff₀ pos).mpr small
  have pr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub nonempty U 2 1
  calc
    ((2 • U-U).card : ℚ≥0) ≤ (((U-U).card : ℚ≥0)/U.card)^3*U.card := by simpa using pr
    _ ≤ Q^3*U.card := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le _) ratio 3) (zero_le _)

private theorem equal_of_short {x y : ℝ} (equal : (x : Real.Angle)=(y : Real.Angle))
    (lower : -(2*π)<x-y) (upper : x-y<2*π) : x=y := by
  have on : ((x-y : ℝ) : Real.Angle)=0 := by rw [Real.Angle.coe_sub,equal,sub_self]
  obtain ⟨j,hj⟩ := Real.Angle.coe_eq_zero_iff.mp on
  rw [zsmul_eq_mul] at hj
  have positive : 0≤2*π := by positivity
  rcases lt_trichotomy j 0 with neg|rfl|pos
  · have jneg : (j:ℝ)≤-1 := by exact_mod_cast (show j≤-1 by omega)
    have le := mul_le_mul_of_nonneg_right jneg positive
    linarith only [hj,le,lower]
  · simp at hj
    linarith only [hj]
  · have jpos : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
    have le := mul_le_mul_of_nonneg_right jpos positive
    linarith only [hj,le,upper]

/-- On [0,3π], reduction modulo 2π has at most two representatives. -/
theorem two_lifts (S : Finset ℝ) (T : Finset Real.Angle)
    (range : ∀ x∈S, 0≤x ∧ x≤3*π)
    (target : ∀ x∈S, (x:Real.Angle)∈T) : S.card ≤ 2*T.card := by
  classical
  let code (x : ℝ) : Real.Angle × Bool := ((x:Real.Angle),decide (x≤3*π/2))
  have inGrid : ∀ x∈S, code x∈T ×ˢ (univ : Finset Bool) :=
    fun x hx => mem_product.mpr ⟨target x hx,mem_univ _⟩
  have inj : Set.InjOn code (S : Set ℝ) := by
    intro x hx y hy eq
    have angle := congrArg Prod.fst eq
    have bin := congrArg Prod.snd eq
    change (x:Real.Angle)=(y:Real.Angle) at angle
    change decide (x≤3*π/2)=decide (y≤3*π/2) at bin
    obtain ⟨xl,xu⟩ := range x hx
    obtain ⟨yl,yu⟩ := range y hy
    by_cases a : x≤3*π/2 <;> by_cases b : y≤3*π/2
    · exact equal_of_short angle (by linarith only [Real.pi_pos,xl,b]) (by linarith only [Real.pi_pos,yl,a])
    · simp [a,b] at bin
    · simp [a,b] at bin
    · exact equal_of_short angle (by linarith only [Real.pi_pos,a,yu]) (by linarith only [Real.pi_pos,b,xu])
  calc
    S.card ≤ (T ×ˢ (univ : Finset Bool)).card := card_le_card_of_injOn code inGrid inj
    _ = 2*T.card := by simp [Nat.mul_comm]

/-- One real lift per occupied angle and principal difference angles give
a translated real sumset controlled by the angular triple difference. -/
theorem real_sum_bound (E V : Finset ℝ) (U : Finset Real.Angle)
    (principal : ∀ e∈E, 0≤e ∧ e≤π) (lifts : ∀ v∈V, 0≤v ∧ v≤2*π)
    (eU : ∀ e∈E, (e:Real.Angle)∈U-U) (vU : ∀ v∈V, (v:Real.Angle)∈U) :
    (E+V).card ≤ 2*(2 • U-U).card := by
  apply two_lifts (E+V) (2 • U-U)
  · intro x hx
    obtain ⟨e,he,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨el,eu⟩ := principal e he
    obtain ⟨vl,vu⟩ := lifts v hv
    exact ⟨add_nonneg el vl,by linarith only [eu,vu]⟩
  · intro x hx
    obtain ⟨e,he,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨a,ha,b,hb,ab⟩ := mem_sub.mp (eU e he)
    apply mem_sub.mpr
    refine ⟨a+(v:Real.Angle),?_,b,hb,?_⟩
    · rw [two_nsmul]
      exact add_mem_add ha (vU v hv)
    · rw [Real.Angle.coe_add,←ab]
      abel

end Erdos132.AngularSumsets
#print axioms Erdos132.AngularSumsets.pluennecke
#print axioms Erdos132.AngularSumsets.two_lifts
#print axioms Erdos132.AngularSumsets.real_sum_bound
