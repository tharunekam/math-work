import W863PowerAvoidance
import W863MacaulayDeterminant

/-! # The registered support bound is closed under finite unions -/

namespace W863CertifiedSupports

open OMA.S_wp_hodge_conjecture W863Avoidance
open scoped BigOperators

/-- Every avoiding tuple on a projective algebraic set has a polynomial
neighborhood of avoiding tuples, normalized to one at the original tuple. -/
theorem certificate_at {n k : ℕ} (Y : Set (HSpace n)) (alg : ProjAlg n Y)
    (u : Coeffs n k → ℂ) (avoids : Avoids Y u) :
    ∃ p : MvPolynomial (Coeffs n k) ℂ, MvPolynomial.eval u p = 1 ∧ p ≠ 0 ∧
      ∀ v : Coeffs n k → ℂ, MvPolynomial.eval v p ≠ 0 → Avoids Y v := by
  obtain ⟨P, hom, cut⟩ := alg
  have defines : ∀ z : Fin (n+1) → ℂ, z ≠ 0 →
      (∀ g ∈ P, MvPolynomial.eval z g = 0) → projPt z ∈ Y :=
    fun z hz zeros => (cut (projPt z)).mpr ⟨z, hz, rfl, zeros⟩
  obtain ⟨D, spans⟩ := W863Macaulay.spanning_at_good P Y u hom defines avoids
  obtain ⟨p, normalized, nonzero, region⟩ :=
    W863MacaulayDeterminant.neighborhood_of_spanning u spans
  refine ⟨p, normalized, nonzero, ?_⟩
  intro v hv
  apply W863PowerAvoidance.avoids_of_coordinate_powers Y P v D (fun x hx => (cut x).mp hx)
  exact region v hv

theorem certified_of_smallSupport {n k : ℕ} {Y : Set (HSpace n)}
    (hY : SmallSupport n k Y) : Certified k Y := by
  obtain ⟨alg, L, hL⟩ := hY
  let u : Coeffs n k → ℂ := fun ji => L ji.1 ji.2
  obtain ⟨p, _, ne, region⟩ := certificate_at Y alg u hL
  exact ⟨p, ne, region⟩

/-- The dimension test in the Hodge registration can always be witnessed by
hyperplanes with natural-number coefficients, even for complex supports. -/
theorem smallSupport_iff_natural {n k : ℕ} (Y : Set (HSpace n)) :
    SmallSupport n k Y ↔ ProjAlg n Y ∧ ∃ u : Coeffs n k → ℕ,
      Avoids Y (fun j => (u j : ℂ)) := by
  constructor
  · intro h
    obtain ⟨p, nonzero, good⟩ := certified_of_smallSupport h
    obtain ⟨u, hu⟩ := common_natural_tuple (Finset.univ : Finset Unit) (fun _ => p)
      (fun _ _ => nonzero)
    exact ⟨h.1, u, good _ (hu () (Finset.mem_univ _))⟩
  · rintro ⟨alg, u, avoids⟩
    exact ⟨alg, fun j i => (u (j,i) : ℂ), avoids⟩

/-- Finite unions preserve the same registered complex dimension bound. -/
theorem smallSupport_finset {n k : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (HSpace n)) (small : ∀ i ∈ s, SmallSupport n k (Y i)) :
    SmallSupport n k (⋃ i ∈ s, Y i) :=
  smallSupport_finset_union s Y (fun i hi => (small i hi).1)
    (fun i hi => certified_of_smallSupport (small i hi))

theorem smallSupport_union {n k : ℕ} {A B : Set (HSpace n)}
    (hA : SmallSupport n k A) (hB : SmallSupport n k B) : SmallSupport n k (A ∪ B) := by
  classical
  obtain ⟨p, hp, goodA⟩ := certified_of_smallSupport hA
  obtain ⟨q, hq, goodB⟩ := certified_of_smallSupport hB
  have witness : ∃ u : Coeffs n k → ℂ, MvPolynomial.eval u (p*q) ≠ 0 := by
    by_contra! zero
    apply mul_ne_zero hp hq
    exact MvPolynomial.funext (fun u => by simpa only [map_zero] using zero u)
  obtain ⟨u, hu⟩ := witness
  rw [map_mul] at hu
  have hp' : MvPolynomial.eval u p ≠ 0 := fun eq => hu (by rw [eq, zero_mul])
  have hq' : MvPolynomial.eval u q ≠ 0 := fun eq => hu (by rw [eq, mul_zero])
  refine ⟨OMA.R_wp_hodge_conjecture_R1.projAlg_union hA.1 hB.1,
    fun j i => u (j,i), ?_⟩
  intro z hz h
  exact h.elim (fun h => goodA u hp' z hz h) (fun h => goodB u hq' z hz h)

end W863CertifiedSupports
