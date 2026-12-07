import QuadraticRamifiedPrime
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Subring.Basic

open scoped ComplexConjugate
namespace Erdos132.QuadraticRamifiedPhysical

/-- A signed input on one coordinate field can be carried to its image
in any larger field by mapping the valuation subring, then reapplying
local domination on the larger ambient field. -/
theorem extend {K L : Type*} [Field K] [Field L] (embed : K →+* L) (V : ValuationSubring K) :
    ∃W : ValuationSubring L,∀u w : K,SignedKrullLevel.SignedRatio V.valuation u w →
      SignedKrullLevel.SignedRatio W.valuation (embed u) (embed w) := by
  let B := V.valuation.valuationSubring.toSubring
  let e := B.equivMapOfInjective embed embed.injective
  let φ := (SignedKrullLevel.red V.valuation).comp e.symm.toRingHom
  obtain ⟨W,all⟩ := SignedValuationDomination.from_specialization (B.map embed) φ
  refine ⟨W,?_⟩
  intro u w h
  obtain ⟨a,eq,sgn⟩ := h
  refine all _ _ ⟨e a,?_,?_⟩
  · change embed (a:K)*embed w=embed u
    rw [←map_mul,eq]
  · have red : φ (e a)=SignedKrullLevel.red V.valuation a := by
      change SignedKrullLevel.red V.valuation (e.symm (e a))=_
      rw [e.symm_apply_apply]
    rcases sgn with p|m
    · exact .inl (red.trans p)
    · exact .inr (red.trans m)

theorem norm_of_equal (K : Type*) [Field K] (embed : K →+* ℂ) (g : K ≃+* K)
    (conjugation : ∀r : K,embed (g r)=conj (embed r)) (u w : K) (nz : w≠0)
    (equal : ‖embed u‖=‖embed w‖) : g (u/w)*(u/w)=1 := by
  have wnz : embed w≠0 := fun e => nz (embed.injective (e.trans (map_zero embed).symm))
  have unit : ‖embed (u/w)‖=1 := by rw [map_div₀,norm_div,equal,div_self (norm_ne_zero_iff.mpr wnz)]
  apply embed.injective
  rw [map_mul,conjugation,map_one,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,unit]
  all_goals norm_num

open IsDedekindDomain
/-- A finite ramified place of the quadratic complex coordinate extension
gives one signed valuation *on the physical complex plane* for all actual
equal-length ratios. The center and rotation-scaling factor are arbitrary. -/
theorem signed {A R K G : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Algebra A R] [Module.Finite A R] [Module.Flat A R]
    [Group G] [Finite G] [MulSemiringAction G R] [IsGaloisGroup G A R]
    (p : Ideal A) (v : HeightOneSpectrum R) [p.IsPrime] [v.asIdeal.LiesOver p]
    [PerfectField p.ResidueField] (degree : Nat.card G=2)
    (ramified : 1<Ideal.ramificationIdxIn p R) (s : G) (g : K ≃+* K)
    (compatible : ∀r : R,g (algebraMap R K r)=algebraMap R K (s • r))
    (embed : K →+* ℂ) (conjugation : ∀r : K,embed (g r)=conj (embed r))
    (S : Set ℂ) (o T : ℂ) (scale : T≠0)
    (coordinates : ∀x∈S,∃r : K,x=o+T*embed r) :
    ∃W : ValuationSubring ℂ,∀a∈S,∀b∈S,∀x∈S,∀y∈S,
      b≠a→dist x y=dist a b→SignedKrullLevel.SignedRatio W.valuation (y-x) (b-a) := by
  obtain ⟨V,base⟩ := QuadraticRamifiedPrime.signed p v degree ramified s g compatible
  obtain ⟨W,lift⟩ := extend embed V
  refine ⟨W,?_⟩
  intro a ha b hb x hx y hy separate equal
  obtain ⟨A₀,eA⟩ := coordinates a ha
  obtain ⟨B₀,eB⟩ := coordinates b hb
  obtain ⟨X₀,eX⟩ := coordinates x hx
  obtain ⟨Y₀,eY⟩ := coordinates y hy
  have first : b-a=T*embed (B₀-A₀) := by rw [eB,eA,map_sub]; ring
  have second : y-x=T*embed (Y₀-X₀) := by rw [eY,eX,map_sub]; ring
  have nz : B₀-A₀≠0 := by
    intro zero
    exact sub_ne_zero.mpr separate (by rw [first,zero,map_zero,mul_zero])
  have physical : ‖embed (Y₀-X₀)‖=‖embed (B₀-A₀)‖ := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr scale)
    rw [←norm_mul,←norm_mul,←first,←second,←dist_eq_norm,←dist_eq_norm]
    exact (dist_comm y x).trans (equal.trans (dist_comm a b))
  obtain ⟨rot,eq,sign⟩ := lift _ _ (base _ _ nz (norm_of_equal K embed g conjugation _ _ nz physical))
  refine ⟨rot,?_,sign⟩
  rw [first,second,←eq]
  ring

end Erdos132.QuadraticRamifiedPhysical
#print axioms Erdos132.QuadraticRamifiedPhysical.extend
#print axioms Erdos132.QuadraticRamifiedPhysical.signed
