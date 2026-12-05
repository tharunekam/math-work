module
public import FleetResearch.W104.A401119.MersenneDetDegree
public import FleetResearch.W104.A401119.MersenneDetRoots
public import FleetResearch.W104.A401119.MersenneLinearColumns
public import FleetResearch.W104.A401119.MersenneSlopeImage

@[expose] public section
namespace A401119.MersenneInjectiveMinors
open Matrix Finset Polynomial A401119.MersenneDetDegree A401119.MersenneDetRoots
  A401119.MersenneLinearColumns A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ} [NeZero m]

/-- An injective linearized slope with zero X coefficient forces every proper
nonempty principal minor of its Dickson matrix to vanish. -/
theorem minor_of_injective (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    (a : Fin m → K) (h0 : a 0=0) (hi : Function.Injective (slope a)) (s : Finset (Fin m))
    (hs : s≠∅) (hu : s≠univ) :
    ((dickson a).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det=0 := by
  apply proper_minor_vanishes _ _ _ hs hu
  rw [← hc]
  apply polynomial_on_units
  · rw [hc]; exact poly_monic _
  · intro y
    obtain ⟨u, hu⟩ := slope_hits_units hc hq a h0 hi y
    rw [eval_charPoly]
    apply slope_root (fun z => by rw [← hc, FiniteField.pow_card]) _ (u:K) _ u.ne_zero
    rw [← hu]
    exact (slope_times_tag a u).symm

#print axioms minor_of_injective
end A401119.MersenneInjectiveMinors
