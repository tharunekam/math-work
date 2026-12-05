import BoseQuarticCriterion
import BosePrimitiveCycle
import BoseOmittedCycle
import BoseOmittedSite
import BoseThreeWeights

namespace W91.BoseQuarticConstruction

open Polynomial W91.BoseQuarticBridge W91.BoseCriticalMoment W91.BoseOmittedSite
open W91.BoseOmittedCycle W91.BosePrimitiveCycle W91.BoseThreeWeights
open W91.OneOmissionScalar W91.BoseQuarticCriterion

noncomputable section

/-- A genuine primitive point on the quartic away from the exceptional
cubic yields a Sidon subset of the integer interval of size r+1, where
r+1 is the order of the finite base field. -/
theorem interval_of_nonexceptional_quartic {M : ℕ} [NeZero M]
    (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hsize : Fintype.card E=(Fintype.card F)^2) (e : ZMod M ≃+ Additive Eˣ)
    (r : ℕ) (hr : 4≤r) (hcard : Fintype.card F=r+1) (hM : M=(r+1)^2-1)
    (x y : E) (hx : x=phase e 1) (hy : y=x^(r+1))
    (hF : (x*y)*(x+y)^2-(x*y)^2-x*y-(x+y)=0)
    (hG : (x+y)^3-5*(x*y)*(x+y)+(x*y)^2+x*y≠0) :
    r+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (r^2-4)) := by
  classical
  have hx0 : x≠0 := by rw [hx]; exact (Additive.toMul (e 1)).ne_zero
  have hy0 : y≠0 := by rw [hy]; exact pow_ne_zero _ hx0
  have hM' : M=r*(r+2) := by rw [hM]; exact Nat.sub_eq_of_eq_add (by ring)
  let w := y/x
  have hw : w=x^r := by
    change y/x=x^r
    rw [hy,pow_succ,mul_div_cancel_right₀ _ hx0]
  have hp : IsPrimitiveRoot w (r+2) := by
    change IsPrimitiveRoot (y/x) (r+2)
    rw [hy,hx]
    exact primitive_direction e r (by omega) hM'
  have hsep : x-y≠0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    have hh : w^1=1 := by change (y/x)^1=1; rw [← he,div_self hx0,pow_one]
    have hb := Nat.le_of_dvd (by decide : 0<1) (hp.dvd_of_pow_eq_one 1 hh)
    omega
  have htr : x+y≠0 := by
    intro hz
    have he : y= -x := by linear_combination hz
    have hh : w^2=1 := by
      change (y/x)^2=1
      rw [he,neg_div,div_self hx0]
      ring
    have hb := Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_pow_eq_one 2 hh)
    omega
  have hchar : (r:E)+1=0 := by
    have h := congrArg (algebraMap F E) (FiniteField.cast_card_eq_zero F)
    simpa [hcard] using h
  have hsign : (-1:E)^r=1 := by
    have h := congrArg (algebraMap F E) (FiniteField.pow_card (-1:F))
    have hh : (-1:E)^(r+1) = -1 := by simpa [hcard] using h
    rw [pow_succ] at hh
    linear_combination -hh
  obtain ⟨c,hc⟩ := primitive_cycle_binomial w (r+2) (by omega) hp
  have hraw : (windowPoly x y (r+1) (2*r+1)).coeff (r*(r+2)) =
      threeWeights (w⁻¹) x/x^(r+2) := by
    rw [normalized_critical_coefficient x y hx0 r (by omega)]
    calc
      _ = ∑ i ∈ Finset.range (2*r+1), siteWeight x r i *
          W91.HermiteNodes.homogeneous [w^(r-1),w^r,w^(r+1),w^i] r := by
        apply Finset.sum_congr rfl
        intro i hi
        change siteWeight x r i *
          (∏ j ∈ (Finset.range (2*r+1)).erase i, (1+C (w^j)*X : Polynomial E)).coeff r = _
        rw [omitted_hermite w c r i (by omega) hp.pow_eq_one (Finset.mem_range.mp hi) hc,hsign,one_mul]
      _ = _ := weighted_sum_eq x w r (by omega) hx0 hw (IsPrimitiveRoot.iff_orderOf.mp hp) hchar
  have hden : x^(r+2)=x*y := (pow_succ' x (r+1)).trans (congrArg (fun z : E => x*z) hy.symm)
  have hinv : w⁻¹=x/y := by simp [w]
  rw [hden,hinv] at hraw
  have hne := (oneOmissionMoment_ne_zero_iff x y hx0 hy0 hsep htr).mpr hG
  have hcoeff : (windowPoly x (x^(r+1)) (r+1) (2*(r+1)-1)).coeff M≠-1 := by
    rw [← hy,show 2*(r+1)-1=2*r+1 by omega,hM',hraw]
    intro hh
    apply hne
    rw [hh]
    ring
  rw [hy] at hF
  simpa using interval_of_critical_coefficient F E hsize e (r+1) (by omega) hcard hM x hx hF hcoeff

end

end W91.BoseQuarticConstruction
