import SignedValuationDomination
import Mathlib.Algebra.Ring.Subring.Basic

/-! A valuation of an arbitrary metric field in which h has nonsquare
value forces a sign specialization of every norm-one a+b√(-h).
No number-field or residue characteristic assumptions occur. -/
namespace Erdos132.QuadraticOddValue
open SignedKrullLevel
variable {F L G : Type*} [Field F] [Field L] [LinearOrderedCommGroupWithZero G]

/-- Every field embedding admits a valuation on its target that detects
the original value-one elements. The codomain value group may grow. -/
theorem extension (v : Valuation F G) (ι : F →+* L) :
    ∃W : ValuationSubring L,∀x : F,W.valuation (ι x)=1→v x=1 := by
  let B := v.valuationSubring.toSubring
  let e := B.equivMapOfInjective ι ι.injective
  let φ := (red v).comp e.symm.toRingHom
  have proper : RingHom.ker φ≠⊤ := by
    intro eq
    have h : (1:B.map ι)∈RingHom.ker φ := by simp [eq]
    have zero : φ 1=0 := h
    simpa using zero
  obtain ⟨W,lift,inc,kill⟩ := SignedValuationDomination.lift_ideal (B.map ι) (RingHom.ker φ) proper
  have small (x : F) (h : v x<1) : W.valuation (ι x)<1 := by
    let a : B := ⟨x,(v.mem_valuationSubring_iff _).mpr h.le⟩
    have inKer : e a∈RingHom.ker φ := by
      change red v (e.symm (e a))=0
      rw [e.symm_apply_apply]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr h)
    have zero := kill _ inKer
    have less := W.valuation.mem_maximalIdeal_iff.mp ((IsLocalRing.residue_eq_zero_iff _).mp zero)
    rw [inc] at less
    exact less
  refine ⟨W,?_⟩
  intro x one
  rcases lt_trichotomy (v x) 1 with low|same|high
  · exact False.elim ((small x low).ne one)
  · exact same
  · have positive := (zero_lt_one' G).trans high
    have low : v x⁻¹<1 := by rw [map_inv₀,←one_div,div_lt_one₀ positive]; exact high
    have impossible := small x⁻¹ low
    simp only [map_inv₀,one,inv_one] at impossible
    exact (lt_irrefl _ impossible).elim

/-- The two summands in the unit norm equation have different valuations.
Only the real component can have unit value. -/
theorem coefficients (v : Valuation F G) (h : F) (odd : ∀r : F,v (h*r^2)≠1)
    (a b : F) (norm : a^2+h*b^2=1) : v a=1 ∧ v (h*b^2)<1 := by
  have an : a≠0 := by
    intro zero
    have eq : h*b^2=1 := by simpa only [zero,zero_pow (by decide : 2≠0),zero_add] using norm
    exact odd b (by rw [eq,map_one])
  have na : v (a^2)≠0 := (v.ne_zero_iff.mpr (pow_ne_zero 2 an))
  have diff : v (a^2)≠v (h*b^2) := by
    intro tie
    apply odd (b/a)
    rw [show h*(b/a)^2=(h*b^2)/(a^2) by rw [div_pow]; ring,map_div₀,←tie,div_self na]
  have maximum : max (v (a^2)) (v (h*b^2))=1 := by
    rw [←v.map_add_of_distinct_val diff,norm,map_one]
  have bl : v (h*b^2)<1 := lt_of_le_of_ne ((le_max_right _ _).trans maximum.le) (odd b)
  have av : v (a^2)=1 := by
    rcases max_cases (v (a^2)) (v (h*b^2)) with z|z
    · exact z.1.symm.trans maximum
    · exact False.elim (bl.ne (z.1.symm.trans maximum))
  rw [map_pow] at av
  have pos := v.pos_iff.mpr an
  have unit : v a=1 := by
    rcases lt_trichotomy (v a) 1 with lo|u|hi
    · have strict : (v a)^2<(1:G)^2 := by gcongr
      rw [av,one_pow] at strict
      exact (lt_irrefl _ strict).elim
    · exact u
    · have strict : (1:G)^2<(v a)^2 := by gcongr
      rw [av,one_pow] at strict
      exact (lt_irrefl _ strict).elim
  exact ⟨unit,bl⟩

/-- The coefficient map remains usable in the ambient value group, even
if that abstract value group itself contains a square root of the old
odd value. Only values of actual base-field elements enter the hypothesis. -/
theorem ambient {H : Type*} [LinearOrderedCommGroupWithZero H] (v : Valuation L H)
    (ι : F →+* L) (h : F) (odd : ∀r : F,v (ι (h*r^2))≠1)
    (w : L) (root : w^2= -ι h) (a b : F) (norm : a^2+h*b^2=1) :
    ∃z : v.valuationSubring,(z:L)=ι a+ι b*w ∧ (red v z=1 ∨ red v z= -1) := by
  let u := Valuation.comap ι v
  obtain ⟨va,vb⟩ := coefficients u h odd a b norm
  change v (ι a)=1 at va
  change v (ι (h*b^2))<1 at vb
  have coeff : (ι b*w)^2= -(ι (h*b^2)) := by
    rw [mul_pow,root,map_mul,map_pow]
    ring
  have small : v (ι b*w)<1 := by
    have square : (v (ι b*w))^2<1 := by rw [←map_pow,coeff,v.map_neg]; exact vb
    by_contra! ge
    have bounds : (1:H)^2≤(v (ι b*w))^2 := by gcongr
    rw [one_pow] at bounds
    exact (not_lt_of_ge bounds) square
  let A : v.valuationSubring := ⟨ι a,(v.mem_valuationSubring_iff _).mpr va.le⟩
  let B : v.valuationSubring := ⟨ι b*w,(v.mem_valuationSubring_iff _).mpr small.le⟩
  have bz : red v B=0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr small)
  have eq : (A+B)*(A-B)=1 := by
    apply Subtype.ext
    change (ι a+ι b*w)*(ι a-ι b*w)=1
    have n := congrArg ι norm
    simp only [map_add,map_mul,map_pow,map_one] at n
    simp only [map_mul,map_pow] at coeff
    linear_combination n-coeff
  have result := congrArg (red v) eq
  simp only [map_mul,map_add,map_sub,map_one,bz,add_zero,sub_zero] at result
  have fact : (red v A-1)*(red v A+1)=0 := by linear_combination result
  refine ⟨A+B,rfl,?_⟩
  rw [map_add,bz,add_zero]
  rcases mul_eq_zero.mp fact with plus|minus
  · exact .inl (sub_eq_zero.mp plus)
  · right; linear_combination minus

/-- A single valuation works for all norm-one coordinate ratios, over an
arbitrary (possibly transcendental) base field and arbitrary value group. -/
theorem rotations (v : Valuation F G) (ι : F →+* L) (h : F)
    (odd : ∀r : F,v (h*r^2)≠1) (w : L) (root : w^2= -(ι h)) :
    ∃W : ValuationSubring L,∀a b : F,a^2+h*b^2=1 →
      ∃z : W.valuation.valuationSubring,(z:L)=ι a+ι b*w ∧
        (red W.valuation z=1 ∨ red W.valuation z= -1) := by
  obtain ⟨W,detect⟩ := extension v ι
  refine ⟨W,?_⟩
  intro a b norm
  exact ambient W.valuation ι h (fun r equal => odd r (detect _ equal)) w root a b norm

end Erdos132.QuadraticOddValue
#print axioms Erdos132.QuadraticOddValue.extension
#print axioms Erdos132.QuadraticOddValue.coefficients
#print axioms Erdos132.QuadraticOddValue.rotations
