import CollisionApproximation
import ScaleDivisibility
import DeterminantStrip
import Mathlib.Data.Nat.Sqrt

/-! A reflective exclusion of all scales on a finite reduced-denominator range. -/
namespace JSP550Finite
open JSP550Defect JSP550Scale JSP550Collision JSP550Strip Finset

def S : ℕ := 1000000000000
def lowers : List ℕ := [1148698354997, 1245730939615, 1319507910772, 1430969081105,
  1643751829517, 1084471771197, 1059223841048]

private theorem lift_bracket {L : ℕ} {r : ℝ} (hr : admissible r)
    (ha : ((L:ℝ)/S)^5 < r) (hb : r < (((L:ℝ)+1)/S)^5) :
    (L:ℝ)/S < fifthRoot r ∧ fifthRoot r < ((L:ℝ)+1)/S := by
  obtain ⟨_, hlo, _, hpow⟩ := admissible_root_spec hr
  constructor
  · apply lt_of_pow_lt_pow_left₀ 5 (zero_le_one.trans hlo.le)
    rwa [hpow]
  · apply lt_of_pow_lt_pow_left₀ 5 (by unfold S; positivity)
    rwa [hpow]

private theorem root_bracket {r : ℝ} (hr : admissible r) :
    ∃ L ∈ lowers, (L:ℝ)/S < fifthRoot r ∧ fifthRoot r < ((L:ℝ)+1)/S := by
  rcases hr with h|h|h|h|h|h|h <;> subst r
  · exact ⟨1148698354997,by decide,lift_bracket (by norm_num [admissible]) (by norm_num [S]) (by norm_num [S])⟩
  · exact ⟨1245730939615,by decide,lift_bracket (by norm_num [admissible]) (by norm_num [S]) (by norm_num [S])⟩
  · exact ⟨1319507910772,by decide,lift_bracket (by norm_num [admissible]) (by norm_num [S]) (by norm_num [S])⟩
  · exact ⟨1430969081105,by decide,lift_bracket (by norm_num [admissible]) (by norm_num [S]) (by norm_num [S])⟩
  · exact ⟨1643751829517,by decide,lift_bracket (by norm_num [admissible]) (by norm_num [S]) (by norm_num [S])⟩
  · exact ⟨1084471771197,by decide,lift_bracket (by norm_num [admissible]) (by norm_num [S]) (by norm_num [S])⟩
  · exact ⟨1059223841048,by decide,lift_bracket (by norm_num [admissible]) (by norm_num [S]) (by norm_num [S])⟩

def numerators (L q : ℕ) : List ℕ :=
  let f := L*q/S
  [f-1,f,f+1]

def survives (L p q : ℕ) : Prop :=
  let e := (L:ℤ)*q - (S:ℤ)*p
  e*q < 2*S ∧ -(q:ℤ) < e

instance (L p q : ℕ) : Decidable (survives L p q) := by unfold survives; infer_instance

private theorem numerator_mem {L q p : ℕ} (hq : 0 < q) (hqS : q ≤ S)
    (hsur : survives L p q) : p ∈ numerators L q := by
  set e := (L:ℤ)*q-(S:ℤ)*p
  obtain ⟨hlo, hhi⟩ := hsur
  change e*q < 2*(S:ℤ) at hlo
  change -(q:ℤ) < e at hhi
  have hu : e < 2*(S:ℤ) := by
    by_cases he : 0 ≤ e
    · have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ q by omega) he
      simpa only [mul_one] using h.trans_lt hlo
    · unfold S; omega
  unfold numerators
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hcast : ((L*q:ℕ):ℤ) = (L:ℤ)*q := by push_cast; rfl
  unfold S at *
  norm_num only [e, S, Nat.cast_ofNat] at hu hhi
  omega

def defect (n : ℕ) : ℕ := (n+5).gcd 12 * (n+4).gcd 6 * (n+3).gcd 2

def scaleOK (p q d : ℕ) : Bool :=
  let n := d*q-3
  let m := d*p-3
  decide (d*q < 3 ∨ m < n+5 ∨ defect n * blockProduct m 5 ≠ defect m * blockProduct n 5)

def checkDir (L q p : ℕ) : Bool :=
  if survives L p q then (List.range ((48*q).sqrt+1)).all (scaleOK p q) else true

def rowsOK (L q : ℕ) : Bool := (numerators L q).all (checkDir L q)

def checkChunk (start count : ℕ) : Bool :=
  (List.range count).all fun j => lowers.all fun L => rowsOK L (start+j)

private theorem collision_direction {n m d p q : ℕ} (hnm : n < m)
    (heq : lcmInterval m 5 = lcmInterval n 5) (hdq : d*q = n+3) (hdp : d*p = m+3) :
    ∃ L ∈ lowers, survives L p q := by
  obtain ⟨r, hr, _, hpos, herr⟩ := collision_approximation hnm heq
  obtain ⟨L, hL, hlo, hhi⟩ := root_bracket hr
  have hd : d ≠ 0 := by intro h; simp [h] at hdq
  have hq : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    simp [hz] at hdq
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hx : (d:ℝ)*q = (n:ℝ)+3 := by exact_mod_cast hdq
  have hy : (d:ℝ)*p = (m:ℝ)+3 := by exact_mod_cast hdp
  have he : ((m:ℝ)+3)/((n:ℝ)+3) = (p:ℝ)/q := by
    rw [← hx, ← hy, mul_div_mul_left _ _ hd']
  have hqle : q ≤ n+3 := by
    rw [← hdq]
    simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ d by omega)
  have hqle' : (q:ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast hqle
  have hden : (2:ℝ)/((n:ℝ)+3)^2 ≤ 2/(q:ℝ)^2 := by gcongr
  rw [he] at hpos herr
  refine ⟨L, hL, ?_⟩
  change ((L:ℤ)*q-(S:ℤ)*p)*q < 2*(S:ℤ) ∧ -(q:ℤ) < (L:ℤ)*q-(S:ℤ)*p
  rw [mul_comm (2:ℤ) (S:ℤ)]
  apply strip_error (α := fifthRoot r) (L := L) (S := S) (C := 2) (p := p) (q := q)
    (by decide) (by exact_mod_cast hq)
  · simpa only [Int.cast_natCast] using hlo
  · simpa only [Int.cast_natCast] using hhi
  · simpa only [Int.cast_natCast] using hpos
  · simpa only [Int.cast_natCast, Int.cast_ofNat] using herr.trans_le hden

/-- A chunk covers all reduced center denominators in its half-open range.
All admissible common scales are covered by the proved global scale bound. -/
theorem chunk_sound {start count n m : ℕ} (hcheck : checkChunk start count = true)
    (hsep : n+5 ≤ m)
    (hlo : start ≤ (n+3)/((n+3).gcd (m+3)))
    (hhi : (n+3)/((n+3).gcd (m+3)) < start+count)
    (hmax : start+count ≤ S+1) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  intro heq
  let d := (n+3).gcd (m+3)
  let q := (n+3)/d
  let p := (m+3)/d
  change start ≤ q at hlo
  change q < start+count at hhi
  have hdq : d*q = n+3 := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
  have hdp : d*p = m+3 := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))
  have hnm : n < m := by omega
  obtain ⟨L, hL, hsur⟩ := collision_direction hnm heq hdq hdp
  have hq : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    simp [hz] at hdq
  have hd := collision_scale_bound hnm heq hdq hdp
  have hj : q-start < count := by omega
  have h1 := List.all_eq_true.mp hcheck (q-start) (List.mem_range.mpr hj)
  rw [show start+(q-start) = q by omega] at h1
  have h2 := List.all_eq_true.mp h1 L hL
  have h3 := List.all_eq_true.mp h2 p (numerator_mem hq (by omega) hsur)
  rw [checkDir, if_pos hsur] at h3
  have h4 := List.all_eq_true.mp h3 d (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hd.le)))
  have hm : d*p-3 = m := by omega
  simp only [scaleOK, hdq, Nat.add_sub_cancel_right, hm, decide_eq_true_eq] at h4
  have eqprod : defect n * blockProduct m 5 = defect m * blockProduct n 5 := by
    rw [blockProduct_eq m 5, blockProduct_eq n 5, heq]
    simp only [five_defect, defect]
    ac_rfl
  omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem certified : checkChunk 1 1000 = true := by decide +kernel

theorem disjoint_five_reduced_den_le_1000 {n m : ℕ} (hsep : n+5 ≤ m)
    (hq : (n+3)/((n+3).gcd (m+3)) ≤ 1000) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  have hd : (n+3).gcd (m+3) ∣ n+3 := Nat.gcd_dvd_left _ _
  have hg := Nat.gcd_pos_of_pos_left (m+3) (by omega : 0 < n+3)
  have hqpos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n+3) hd) hg
  exact chunk_sound certified hsep (by omega) (by omega) (by decide)

#print axioms chunk_sound
#print axioms disjoint_five_reduced_den_le_1000

end JSP550Finite
