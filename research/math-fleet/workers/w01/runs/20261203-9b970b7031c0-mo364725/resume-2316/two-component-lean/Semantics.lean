import Certificates
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Rat.Cast.Order

namespace W01MO364725.TwoComponent

theorem single_subset (m i : Nat) (h : m.testBit i = true) :
    (1 <<< i) &&& m = 1 <<< i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases e : i = j
  · subst j; simp [h]
  · simp [e]

theorem faceMask_subset (m : Nat) (t : List Int) (h : fits m t = true) :
    faceMask t &&& m = faceMask t := by
  induction t with
  | nil => simp [faceMask]
  | cons v vs ih =>
    have hs : (v == 0 || selected m (v.natAbs-1)) = true ∧ fits m vs = true := by
      simpa only [fits, List.all_cons, Bool.and_eq_true] using h
    simp only [faceMask, Nat.and_or_distrib_right, ih hs.2]
    by_cases hv : v = 0
    · simp [singleMask, hv]
    · have hv' : m.testBit (v.natAbs-1) = true := by
        simpa [hv,selected] using hs.1
      rw [singleMask, if_neg hv, single_subset m _ hv']

theorem blocked_mono (u m i : Nat) (h : u &&& m = u) (hu : blocked u i = true) :
    blocked m i = true := by
  obtain ⟨b,hb,hu'⟩ := List.any_eq_true.mp hu
  have hbu : b &&& u = b := beq_iff_eq.mp hu'
  apply List.any_eq_true.mpr
  refine ⟨b,hb,beq_iff_eq.mpr ?_⟩
  calc b &&& m = (b &&& u) &&& m := by rw [hbu]
       _ = b &&& (u &&& m) := Nat.and_assoc ..
       _ = b := by rw [h,hbu]

/-- A supported integral kernel vector and an integer weight killing all feasible rows. -/
theorem excluded_certificate (m : Nat) (hm : m < 4096) (hc : candidate m = true)
    (hne : m ≠ survivor) :
    ∃ w z : Array Int, supported m z = true ∧ physical z = (0,0) ∧ vectorDot w z ≠ 0 ∧
      ∀ t ∈ patterns.toList, fits m t = true → evalW w t = 0 := by
  have hw : witnessOK m = true := by simpa [maskOK, hc, hne] using all_masks m hm
  simp only [witnessOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne] at hw
  obtain ⟨⟨⟨⟨⟨hi, _⟩,hfree⟩,hs⟩,hp⟩,hv⟩ := hw
  refine ⟨_,_,hs,hp,hv,?_⟩
  intro t ht hf
  have hb := all_patterns_bad _ hi t ht
  rcases Bool.or_eq_true_iff.mp hb with h0 | hb
  · exact beq_iff_eq.mp h0
  · have := blocked_mono _ _ _ (faceMask_subset m t hf) hb
    simp_all

/-- Coefficients of signed face types live in the free rational vector space. -/
abbrev Space := Nat →₀ ℚ
noncomputable section

def oneFace (c : Int) : Space :=
  if c > 0 then Finsupp.single (c.natAbs-1) 1
  else if c < 0 then Finsupp.single (c.natAbs-1) (-1) else 0
def relation (t : List Int) : Space := (t.map oneFace).sum
def embed (z : Array Int) : Space :=
  (indices.map (fun i => Finsupp.single i ((z[i]! : Int) : ℚ))).sum
def functional (w : Array Int) : Space →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun i => ((w[i]! : Int) : ℚ))

theorem apply_one (w : Array Int) (c : Int) :
    functional w (oneFace c) = (term w c : ℚ) := by
  by_cases hp : c > 0
  · simp [oneFace,term,hp,functional]
  · by_cases hn : c < 0 <;> simp [oneFace,term,hp,hn,functional]

theorem apply_relation (w : Array Int) (t : List Int) :
    functional w (relation t) = (evalW w t : ℚ) := by
  induction t with
  | nil => simp [relation,evalW]
  | cons x xs ih =>
    simp only [relation,evalW,List.map_cons,List.sum_cons,map_add,Int.cast_add] at *
    rw [apply_one,ih]

theorem apply_embed (w z : Array Int) :
    functional w (embed z) = (vectorDot w z : ℚ) := by
  unfold embed vectorDot
  generalize indices = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,map_add,Int.cast_add,Int.cast_mul,ih]
    simp [functional, mul_comm]

theorem detected_outside_span (w z : Array Int) (T : Set (List Int))
    (hn : vectorDot w z ≠ 0) (ht : ∀ t ∈ T, evalW w t = 0) :
    embed z ∉ Submodule.span ℚ (relation '' T) := by
  intro hz
  have hle : Submodule.span ℚ (relation '' T) ≤ LinearMap.ker (functional w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht',rfl⟩
    simp [LinearMap.mem_ker,apply_relation,ht t ht']
  have hz' := LinearMap.mem_ker.mp (hle hz)
  rw [apply_embed] at hz'
  exact hn (by exact_mod_cast hz')

#print axioms faceMask_subset
#print axioms blocked_mono
#print axioms excluded_certificate
#print axioms apply_one
#print axioms apply_relation
#print axioms apply_embed
#print axioms detected_outside_span
end
end W01MO364725.TwoComponent
