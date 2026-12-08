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


/-- A completely explicit integer horizon for one real power recurrence at degree j+1. -/
def powerRecurrenceHorizon (j Q : ℕ) : ℕ :=
  let A := 4*Q^2
  let V := (j+1).factorial*Q^2*overlapProduct A j
  2*overlapLoss A j+2*V+overlapFinal A j*V^j*Q+1

/-- A short positive recurrence for a real phase of every positive integer degree. -/
theorem power_recurrence_all_degrees (j : ℕ) (α : ℝ) (Q : ℕ) (q1 : 1≤Q) :
    ∃ (r : ℕ) (z : ℤ), 1≤r ∧ r≤powerRecurrenceHorizon j Q ∧
      |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q1 with rfl | q2
  · refine ⟨1,round α,le_rfl,?_,?_⟩
    · unfold powerRecurrenceHorizon
      omega
    · have h := abs_sub_round α
      simp only [Nat.cast_one,one_pow,mul_one,inv_one]
      linarith
  let A := 4*Q^2
  let B := overlapFinal A j
  let V := (j+1).factorial*Q^2*overlapProduct A j
  let R := powerRecurrenceHorizon j Q
  have formula : R=2*overlapLoss A j+2*V+B*V^j*Q+1 := rfl
  have apos : 0<A := Nat.mul_pos (by decide) (pow_pos (by omega) 2)
  have bp : 0<B := overlapFinal_pos A j apos
  have rp : 1≤R := by omega
  by_contra no
  push Not at no
  obtain ⟨h,hh,signal⟩ := positive_harmonic_of_recurrence_failure
    (fun r=>α*(r:ℝ)^(j+1)) q2 rp
    (fun r lo hi => (no r (round (α*(r:ℝ)^(j+1))) lo hi).le)
  rw [mem_Icc] at hh
  have high : (R:ℝ)/(A:ℝ)≤
      ‖∑ t∈Icc 1 R,recurPhase ((h:ℝ)*(α*(t:ℝ)^(j+1)))‖ := by
    simpa [A] using signal
  obtain ⟨ds,len,prod0,prodcap,loss,final⟩ :=
    many_actual_overlap_shifts j A R _ apos (by omega) high
  let v := (j+1).factorial*h*ds.prod
  let z := round ((v:ℝ)*α)
  let δ : ℝ := |(v:ℝ)*α-(z:ℝ)|
  have vpos : 1≤v := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hh.1) prod0
  have vcap : v≤V := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega : h≤Q^2)) prodcap
  have shrink : (v:ℝ)^j*δ≤(Q:ℝ)⁻¹ := by
    by_cases zero : δ=0
    · rw [zero,mul_zero]
      positivity
    have nn : 0≤δ := abs_nonneg _
    have δp : 0<δ := lt_of_le_of_ne nn (Ne.symm zero)
    have br : (0:ℝ)<B := by exact_mod_cast bp
    have qr : (0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
    have phase := norm_sampled_power_is_linear ds j h (R-ds.sum) α len
    have geom := geom_phase_le (t:=(v:ℝ)*α) δp (le_refl δ) (R-ds.sum)
    have m : ((R-ds.sum:ℕ):ℝ)/(B:ℝ) ≤ (2*δ)⁻¹ := (final.trans_eq phase).trans geom
    have half : (R:ℝ) ≤ ((R-ds.sum:ℕ):ℝ)+((R-ds.sum:ℕ):ℝ) := by
      exact_mod_cast (show R ≤ (R-ds.sum)+(R-ds.sum) by omega)
    have scaled := (div_le_div_iff₀ br (show 0<2*δ by positivity)).mp
      (show ((R-ds.sum:ℕ):ℝ)/(B:ℝ)≤1/(2*δ) by simpa only [one_div] using m)
    have bd : (R:ℝ)*δ≤(B:ℝ) := by
      have t := mul_le_mul_of_nonneg_right half nn
      nlinarith only [scaled,t]
    have req : (B:ℝ)*(V:ℝ)^j*(Q:ℝ)≤(R:ℝ) := by
      exact_mod_cast (show B*V^j*Q≤R by omega)
    have whole : (B:ℝ)*((V:ℝ)^j*δ*(Q:ℝ))≤(B:ℝ)*1 := by
      calc
        _ = ((B:ℝ)*(V:ℝ)^j*(Q:ℝ))*δ := by ring
        _ ≤ (R:ℝ)*δ := mul_le_mul_of_nonneg_right req nn
        _ ≤ _ := by simpa only [mul_one] using bd
    have vc : (v:ℝ)^j≤(V:ℝ)^j := by exact_mod_cast Nat.pow_le_pow_left vcap j
    calc
      _ ≤ (V:ℝ)^j*δ := mul_le_mul_of_nonneg_right vc nn
      _ ≤ (Q:ℝ)⁻¹ := by
        rw [←one_div]
        exact (le_div_iff₀ qr).mpr ((mul_le_mul_left br).mp whole)
  have bad := no v ((v:ℤ)^j*z) vpos ((show V≤R by omega).trans' vcap)
  have distance : |α*(v:ℝ)^(j+1)-(((v:ℤ)^j*z:ℤ):ℝ)|=(v:ℝ)^j*δ := by
    have algebra : α*(v:ℝ)^(j+1)-(((v:ℤ)^j*z:ℤ):ℝ)=(v:ℝ)^j*((v:ℝ)*α-(z:ℝ)) := by
      push_cast
      rw [pow_succ]
      ring
    rw [algebra, abs_mul, abs_of_nonneg (show 0≤(v:ℝ)^j by positivity)]
  rw [distance] at bad
  exact (not_lt_of_ge shrink) bad

end E138Regularity.Higher
