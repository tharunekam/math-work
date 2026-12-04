module

public import FiniteTypeDecomposition

@[expose] public section

namespace ProfiniteDomain.RealPointMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition Filter Topology

/-- The first-order terms of the Euler logarithm, evaluated on the real axis. -/
noncomputable def normalizedMass (A : Type) [CommRing A] (d : ℕ) (t : ℝ) : ℝ :=
  (∑' m : MaximalSpectrum A, (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t))) /
    Real.log (1 / t)

variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Closed-point matching preserves the normalized point sum identically, even before
a convergence or asymptotic estimate is established. -/
theorem normalizedMass_eq (e : profCompl R ≃+* profCompl S) (d : ℕ) :
    normalizedMass R d = normalizedMass S d := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  funext t
  unfold normalizedMass
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum R, (Nat.card (S ⧸ (σ m).1) : ℝ) ^ (-((d : ℝ) + t)) := by
      apply tsum_congr
      intro m
      obtain ⟨g⟩ := (hσ m).2
      rw [Nat.card_congr g.toEquiv]
    _ = _ := σ.tsum_eq (fun m : MaximalSpectrum S =>
      (Nat.card (S ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t)))

/-- Number of ordinary minimal components of the specified dimension. -/
noncomputable def componentCount (A : Type) [CommRing A] (d : ℕ) : ℕ :=
  Nat.card {P : minimalPrimes A // ringKrullDim (A ⧸ P.1) = d}

/-- A single minimal prime in a reduced ring is zero and is prime. -/
theorem isDomain_iff_reduced_one_component (A : Type) [CommRing A] :
    IsDomain A ↔ IsReduced A ∧ Nat.card (minimalPrimes A) = 1 := by
  classical
  constructor
  · intro hd
    let : IsDomain A := hd
    refine ⟨inferInstance, ?_⟩
    rw [IsDomain.minimalPrimes_eq_singleton_bot A]
    exact Nat.card_unique
  · rintro ⟨hr, h1⟩
    obtain ⟨P, hP⟩ := Nat.card_eq_one_iff_exists.mp h1
    have hs : minimalPrimes A = {P.1} := by
      ext I
      exact ⟨fun h => congrArg Subtype.val (hP ⟨I,h⟩),
        fun h => (Set.mem_singleton_iff.mp h) ▸ P.2⟩
    have hi : sInf (minimalPrimes A) = nilradical A :=
      Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A))
    rw [hs, sInf_singleton, nilradical_eq_bot_iff.mpr hr] at hi
    have hp : (⊥ : Ideal A).IsPrime := hi ▸ P.2.1.1
    exact (RingEquiv.quotientBot A).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

/-- With every component in dimension d, counting just those components counts all of them. -/
theorem componentCount_of_equidimensional (A : Type) [CommRing A] (d : ℕ)
    (h : ∀ P : minimalPrimes A, ringKrullDim (A ⧸ P.1) = d) :
    componentCount A d = Nat.card (minimalPrimes A) := by
  apply Nat.card_congr
  exact { toFun := Subtype.val, invFun := fun P => ⟨P, h P⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Once Serre's real-axis component estimates have been established on both sides,
an abstract completion isomorphism suffices to compare the component counts. -/
theorem componentCount_eq_of_limits (e : profCompl R ≃+* profCompl S) (d : ℕ)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    componentCount R d = componentCount S d := by
  rw [normalizedMass_eq e d] at r
  exact_mod_cast tendsto_nhds_unique r s

/-- The registered conclusion from precisely the reducedness, dimension and real-axis
estimates. This theorem does not discharge or assume as axioms these hypotheses. -/
theorem domain_transfer_of_mass_estimates (e : profCompl R ≃+* profCompl S)
    (sourceDomain : IsDomain R) (targetReduced : IsReduced S) (d : ℕ)
    (rd : ∀ P : minimalPrimes R, ringKrullDim (R ⧸ P.1) = d)
    (sd : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    IsDomain S := by
  have h := componentCount_eq_of_limits e d r s
  rw [componentCount_of_equidimensional R d rd, componentCount_of_equidimensional S d sd] at h
  exact (isDomain_iff_reduced_one_component S).2
    ⟨targetReduced, h.symm.trans ((isDomain_iff_reduced_one_component R).1 sourceDomain).2⟩

end ProfiniteDomain.RealPointMass
