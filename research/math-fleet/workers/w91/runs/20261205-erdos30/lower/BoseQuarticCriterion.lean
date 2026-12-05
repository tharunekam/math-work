import BoseCriticalMoment

namespace W91.BoseQuarticCriterion

open Polynomial W91.BoseQuarticBridge W91.BoseQuarticField W91.BoseCriticalMoment

noncomputable section

/-- A primitive solution of the quartic and a nonexceptional middle
coefficient now suffice for the integer Sidon bound, with no geometric
empty-window premise. Both conditions are identities in the chosen field. -/
theorem interval_of_critical_coefficient {M : ℕ} [NeZero M]
    (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hsize : Fintype.card E=(Fintype.card F)^2) (e : ZMod M ≃+ Additive Eˣ)
    (q : ℕ) (hq : 5≤q) (hcard : Fintype.card F=q) (hM : M=q^2-1)
    (x : E) (hx : x=phase e 1)
    (hF : (x*x^q)*(x+x^q)^2-(x*x^q)^2-x*x^q-(x+x^q)=0)
    (hcoeff : (windowPoly x (x^q) q (2*q-1)).coeff M≠-1) :
    q ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((q-1)^2-4)) :=
  quartic_interval_of_quadratic_field F E hsize e q hq hcard hM x hx hF
    (critical_coefficient_empty_arc F hsize e q (by omega) hcard hM x hx hcoeff)

end

end W91.BoseQuarticCriterion
