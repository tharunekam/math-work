module
public import FleetResearch.W104.A401119.MersenneDetDegree
public import FleetResearch.W104.A401119.MersenneDetRoots
public import FleetResearch.W104.A401119.MersenneMarkedSubmatrix

@[expose] public section
namespace A401119.MersenneLongRun
open Matrix Finset Polynomial A401119.MersenneDetDegree A401119.MersenneDetRoots
  A401119.MersenneLinearColumns A401119.MersenneMarkedSubmatrix A401119.MersenneTail
  A401119.MersenneSlopeImage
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

/-- For m<k≤2m−2 the partial-trace slope has two distinct nonzero half-field
inputs with the same value. -/
theorem long_run_has_collision (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    {r : ℕ} (hr : 0<r) (hrm : r+2≤m) :
    ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) (m+r)) := by
  intro h
  have hi : Function.Injective (slope (tail (K:=K) (m:=m) r)) := by
    intro x y hh
    apply h
    simpa only [reduce_long hc (by omega : r≤m)] using hh
  have hz : tail (K:=K) (m:=m) r 0=0 := by simp [tail,hr.not_ge]
  obtain ⟨s,hs,hu,hn⟩ := has_proper_minor (K:=K) hr hrm
  exact hn (minor_of_injective hc hq _ hz hi s hs hu)

#print axioms minor_of_injective
#print axioms long_run_has_collision
end A401119.MersenneLongRun
