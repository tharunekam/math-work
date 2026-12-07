import SignedKrullLevel
import Mathlib.Analysis.Complex.Basic

open scoped ComplexConjugate
namespace Erdos132.JointValuationDigits
open SignedKrullLevel

variable {G : Type*} [LinearOrderedCommGroupWithZero G]
variable (v : Valuation ℂ G)

/-- Writing conjugate digits with the same valuation keeps their target field
literally identical even when the two valuation filtrations differ. -/
noncomputable def companion : Valuation ℂ G := Valuation.comap (starRingEnd ℂ) v

@[simp] theorem companion_apply (z : ℂ) : companion v z=v (conj z) := rfl

private theorem conjugate_ne {z : ℂ} (nz : z≠0) : conj z≠0 :=
  fun h => nz ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))

def Fits (e z : ℂ) : Prop := v z≤v e ∧ v (conj z)≤v (conj e)

noncomputable def digits (e : ℂ) (nz : e≠0) (z : ℂ) (fits : Fits v e z) :
    Residue v × Residue v :=
  (displacement v e nz z fits.1,displacement v (conj e) (conjugate_ne nz) (conj z) fits.2)

noncomputable def unitLift (a : ℂ) (unit : v a=1) : v.valuationSubring :=
  ⟨a,(v.mem_valuationSubring_iff _).mpr unit.le⟩

noncomputable def phase (a : ℂ) (unit : v a=1) : Residue v := red v (unitLift v a unit)

theorem conjugate_unit {a : ℂ} (unit : v a=1) (p : ‖a‖=1) : v (conj a)=1 := by
  have product : conj a*a=1 := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,p]
    norm_num
  have h := congrArg v product
  simpa only [v.map_mul,v.map_one,unit,mul_one] using h

theorem reciprocal {a : ℂ} (unit : v a=1) (p : ‖a‖=1) :
    phase v (conj a) (conjugate_unit v unit p)=(phase v a unit)⁻¹ := by
  have product : conj a*a=1 := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,p]
    norm_num
  have integral : unitLift v (conj a) (conjugate_unit v unit p)*unitLift v a unit=1 := by
    apply Subtype.ext
    exact product
  have r : phase v (conj a) (conjugate_unit v unit p)*phase v a unit=1 := by
    simpa only [phase,map_mul,map_one] using congrArg (red v) integral
  have nz : phase v a unit≠0 := by intro h; rw [h,mul_zero] at r; exact zero_ne_one r
  rw [←one_div]
  exact (eq_div_iff nz).mpr r

private theorem mul_digit (e : ℂ) (nz : e≠0) (a : ℂ) (unit : v a=1)
    (z : ℂ) (hz : v z≤v e) (h : v (a*z)≤v e) :
    displacement v e nz (a*z) h=phase v a unit*displacement v e nz z hz := by
  have eq : normalized v e nz (a*z) h=unitLift v a unit*normalized v e nz z hz := by
    apply Subtype.ext
    change (a*z)/e=a*(z/e)
    ring
  unfold displacement phase
  rw [eq,map_mul]

/-- Simultaneous action, with no requirement that either coordinate is
nonzero. In particular this also applies to a horizontal diameter vector. -/
theorem transform (e : ℂ) (nz : e≠0) (a : ℂ) (unit : v a=1) (p : ‖a‖=1)
    (z : ℂ) (hz : Fits v e z) :
    ∃ h : Fits v e (a*z),digits v e nz (a*z) h=
      (phase v a unit*(digits v e nz z hz).1,(phase v a unit)⁻¹*(digits v e nz z hz).2) := by
  have cu := conjugate_unit v unit p
  have h : Fits v e (a*z) := by
    constructor
    · simpa only [v.map_mul,unit,one_mul] using hz.1
    · simpa only [map_mul,v.map_mul,cu,one_mul] using hz.2
  refine ⟨h,Prod.ext (mul_digit v e nz a unit z hz.1 h.1) ?_⟩
  change displacement v (conj e) (conjugate_ne nz) (conj (a*z)) h.2=_
  have hc : v (conj a*conj z)≤v (conj e) := by simpa only [map_mul] using h.2
  have v₂ := mul_digit v (conj e) (conjugate_ne nz) (conj a) cu (conj z) hz.2 hc
  rw [reciprocal v unit p] at v₂
  simpa only [map_mul,digits] using v₂

/-- Equality of physical displacement lengths gives exactly the reciprocal
digit action at the two conjugate places as soon as the actual ratio is a unit. -/
theorem equal_displacements (e u w : ℂ) (ne : e≠0) (nw : w≠0) (same : ‖u‖=‖w‖)
    (unit : v (u/w)=1) (hw : Fits v e w) :
    ∃ h : Fits v e u,digits v e ne u h=
      (phase v (u/w) unit*(digits v e ne w hw).1,
        (phase v (u/w) unit)⁻¹*(digits v e ne w hw).2) := by
  have norm : ‖u/w‖=1 := by rw [norm_div,same,div_self (norm_ne_zero_iff.mpr nw)]
  simpa only [div_mul_cancel₀ u nw] using transform v e ne (u/w) unit norm w hw

end Erdos132.JointValuationDigits
#print axioms Erdos132.JointValuationDigits.reciprocal
#print axioms Erdos132.JointValuationDigits.transform
#print axioms Erdos132.JointValuationDigits.equal_displacements
