module

public import FiniteTypeDecomposition

@[expose] public section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

omit [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] in
/-- An integer vanishes at a closed point precisely when its image is zero in
the residue field. Abstract residue-ring isomorphisms therefore preserve this condition. -/
theorem int_mem_iff_of_residueEquiv (r : MaximalSpectrum R) (s : MaximalSpectrum S)
    (g : (R ⧸ r.1) ≃+* (S ⧸ s.1)) (z : ℤ) : (z : R) ∈ r.1 ↔ (z : S) ∈ s.1 := by
  have criterion (A : Type) [CommRing A] (I : Ideal A) :
      (z : A) ∈ I ↔ (z : A ⧸ I) = 0 := by
    simpa only [map_intCast] using (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := (z : A))).symm
  rw [criterion, criterion]
  constructor
  · intro h
    simpa only [map_intCast, map_zero] using congrArg g h
  · intro h
    simpa only [map_intCast, map_zero] using congrArg g.symm h

/-- Restricting to the principal open where an integer is invertible preserves
both the matched completed stalks and the residue-field isomorphisms. -/
theorem exists_matching_away (e : profCompl R ≃+* profCompl S) (z : ℤ) :
    ∃ σ : {r : MaximalSpectrum R // (z : R) ∉ r.1} ≃ {s : MaximalSpectrum S // (z : S) ∉ s.1},
      ∀ r, Nonempty (Completed r.1 ≃+* Completed (σ r).1) ∧
        Nonempty ((R ⧸ r.1.1) ≃+* (S ⧸ (σ r).1.1)) := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  have keep (r : MaximalSpectrum R) : (z : R) ∉ r.1 ↔ (z : S) ∉ (σ r).1 := by
    obtain ⟨g⟩ := (hσ r).2
    exact (int_mem_iff_of_residueEquiv r (σ r) g z).not
  exact ⟨σ.subtypeEquiv keep, fun r => hσ r.1⟩

/-- The actual coefficient at each norm in the Euler product restricted to the
principal open D(z) agrees. This does not equate a restricted and an unrestricted sum. -/
theorem awayClosedPointCount_eq (e : profCompl R ≃+* profCompl S) (z : ℤ) (q : ℕ) :
    Nat.card {r : MaximalSpectrum R // (z : R) ∉ r.1 ∧ Nat.card (R ⧸ r.1) = q} =
      Nat.card {s : MaximalSpectrum S // (z : S) ∉ s.1 ∧ Nat.card (S ⧸ s.1) = q} := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  apply Nat.card_congr (σ.subtypeEquiv ?_)
  intro r
  obtain ⟨g⟩ := (hσ r).2
  rw [int_mem_iff_of_residueEquiv r (σ r) g z, Nat.card_congr g.toEquiv]

end ProfiniteDomain.Decomposition
