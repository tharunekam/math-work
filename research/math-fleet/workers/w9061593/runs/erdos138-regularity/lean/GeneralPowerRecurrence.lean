import CubicPowerFreezing
import MixedPowerDifferences

namespace E138Regularity.Higher

open Finset
open scoped BigOperators

/-- The three recurrence budgets are respectively the sum of allowed
endpoint losses, the product cap for the actual shifts, and the final
denominator in the long supported exponential sum. -/
def overlapLoss : ℕ → ℕ → ℕ
  | _,0 => 0
  | A,j+1 => 8*A^2 + overlapLoss (4*A^2) j

def overlapProduct : ℕ → ℕ → ℕ
  | _,0 => 1
  | A,j+1 => 8*A^2 * overlapProduct (4*A^2) j

def overlapFinal : ℕ → ℕ → ℕ
  | A,0 => A
  | A,j+1 => overlapFinal (4*A^2) j

private theorem overlapFinal_pos (A j : ℕ) (h : 0<A) : 0<overlapFinal A j := by
  induction j generalizing A with
  | zero => exact h
  | succ j ih => exact ih _ (Nat.mul_pos (by decide) (pow_pos h 2))

/-- Natural-index forward differences, applied in the selected order. -/
def sampledDifferences : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [],f => f
  | d::ds,f => sampledDifferences ds (fun x=>f (x+d)-f x)

private theorem many_actual_overlap_shifts (j A R : ℕ) (f : ℕ → ℝ) (hA : 0<A)
    (fits : overlapLoss A j ≤ R)
    (large : (R:ℝ)/(A:ℝ) ≤ ‖∑ t∈Icc 1 R,recurPhase (f t)‖) :
    ∃ ds : List ℕ, ds.length=j ∧ 0<ds.prod ∧ ds.prod≤overlapProduct A j ∧
      ds.sum≤overlapLoss A j ∧
      ((R-ds.sum:ℕ):ℝ)/(overlapFinal A j:ℝ) ≤
        ‖∑ t ∈ Icc 1 (R-ds.sum), recurPhase (sampledDifferences ds f t)‖ := by
  induction j generalizing A R f with
  | zero =>
      refine ⟨[],rfl,by decide,le_rfl,le_rfl,?_⟩
      simpa [sampledDifferences,overlapFinal] using large
  | succ j ih =>
      change 8*A^2+overlapLoss (4*A^2) j≤R at fits
      obtain ⟨d,hd,heavy⟩ := extract_phase_derivative f hA (by omega) large
      rw [mem_Icc] at hd
      let F : ℕ → ℝ := fun t => f (t+d)-f t
      have hC : 0<4*A^2 := Nat.mul_pos (by decide) (pow_pos hA 2)
      have smaller : ((R-d:ℕ):ℝ)/((4*A^2:ℕ):ℝ) ≤
          ‖∑ t ∈ Icc 1 (R-d),recurPhase (F t)‖ := by
        push_cast
        apply le_trans _ heavy
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le R d
      obtain ⟨ds,length,pos,prod,loss,signal⟩ := ih (4*A^2) (R-d) F hC (by omega) smaller
      refine ⟨d::ds,by simp [length],Nat.mul_pos hd.1 pos,
        Nat.mul_le_mul (by omega : d≤8*A^2) prod,?_,?_⟩
      · change d+ds.sum≤8*A^2+overlapLoss (4*A^2) j
        omega
      · have diff : R-(d+ds.sum)=R-d-ds.sum := by omega
        simpa only [List.sum_cons,diff,overlapFinal,sampledDifferences,F] using signal

private theorem sampled_is_polynomial_difference (ds : List ℕ) (f : ℝ → ℝ) (x : ℕ) :
    sampledDifferences ds (fun t=>f (t:ℝ)) x =
      OMA.MixedPowerDifferences.differences (ds.map (fun d=>(d:ℝ))) f (x:ℝ) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons d ds ih =>
      change sampledDifferences ds (fun t=> f ((t+d:ℕ):ℝ)-f (t:ℝ)) x =
        OMA.MixedPowerDifferences.differences (ds.map (fun e=>(e:ℝ)))
          (OMA.MixedPowerDifferences.shiftDiff (d:ℝ) f) (x:ℝ)
      rw [←ih]
      apply congrArg (fun g => sampledDifferences ds g x)
      funext t
      change f ((t+d:ℕ):ℝ)-f (t:ℝ)=f ((t:ℝ)+(d:ℝ))-f (t:ℝ)
      rw [Nat.cast_add]

private theorem cast_prod_shifts (ds : List ℕ) :
    (ds.map (fun d=>(d:ℝ))).prod=(ds.prod:ℝ) := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [ih]

/-- All selected shifts are positive and belong to the genuine supported
overlap calculation. The resulting polynomial has the indicated single
linear frequency, including for an empty list of shifts. -/
theorem norm_sampled_power_is_linear (ds : List ℕ) (j h M : ℕ) (α : ℝ)
    (len : ds.length=j) :
    ‖∑ t∈Icc 1 M, recurPhase (sampledDifferences ds
      (fun k=>(h:ℝ)*(α*(k:ℝ)^(j+1))) t)‖ =
    ‖∑ t∈range M, recurPhase ((t:ℝ)*((((j+1).factorial*h*ds.prod:ℕ):ℝ)*α))‖ := by
  let ds' := ds.map (fun d=>(d:ℝ))
  let F : ℝ → ℝ := fun x=>x^(j+1)
  let c := (h:ℝ)*α*(OMA.MixedPowerDifferences.differences ds' F 0)
  have length : ds'.length=j := by simpa [ds'] using len
  have prod : ds'.prod=(ds.prod:ℝ) := cast_prod_shifts ds
  have point (t : ℕ) : sampledDifferences ds (fun k => (h:ℝ)*(α*(k:ℝ)^(j+1))) t =
      (t:ℝ)*((((j+1).factorial*h*ds.prod:ℕ):ℝ)*α)+c := by
    have inter := sampled_is_polynomial_difference ds (((h:ℝ)*α) • F) t
    have f_eq : (fun k : ℕ => (h:ℝ)*(α*(k:ℝ)^(j+1))) =
        fun k : ℕ => ((((h:ℝ)*α) • F) (k:ℝ)) := by
      funext k
      change (h:ℝ)*(α*(k:ℝ)^(j+1))=((h:ℝ)*α)*(k:ℝ)^(j+1)
      ring
    rw [f_eq, inter]
    change OMA.MixedPowerDifferences.differences ds' (((h:ℝ)*α) • F) (t:ℝ)=_
    rw [map_smul]
    change (h:ℝ)*α*(OMA.MixedPowerDifferences.differences ds' F (t:ℝ))=_
    have aff := OMA.MixedPowerDifferences.mixed_power_affine ds' (t:ℝ)
    rw [length,prod] at aff
    change OMA.MixedPowerDifferences.differences ds' F (t:ℝ) =
      OMA.MixedPowerDifferences.differences ds' F 0 +
        ((j+1).factorial:ℝ)*(ds.prod:ℝ)*(t:ℝ) at aff
    rw [aff]
    dsimp [c]
    push_cast
    ring
  simp_rw [point]
  exact norm_linear_phase_translated_Icc _ c M

end E138Regularity.Higher
