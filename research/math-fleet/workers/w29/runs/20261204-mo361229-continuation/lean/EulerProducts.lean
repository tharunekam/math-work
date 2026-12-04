namespace ProfiniteDomain.ArithmeticInvariants

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- A norm-preserving closed-point bijection reindexes any topological Euler product. -/
theorem tprod_normFactors_eq {M : Type*} [CommMonoid M] [TopologicalSpace M] [T2Space M]
    (e : profCompl R ≃+* profCompl S) (f : ℕ → M) :
    (∏' m : MaximalSpectrum R, f (Nat.card (R ⧸ m.1))) =
    ∏' n : MaximalSpectrum S, f (Nat.card (S ⧸ n.1)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  have hc (m : MaximalSpectrum R) : Nat.card (R ⧸ m.1) = Nat.card (S ⧸ (σ m).1) := by
    obtain ⟨g⟩ := (hσ m).2
    exact Nat.card_congr g.toEquiv
  calc
    _ = ∏' m : MaximalSpectrum R, f (Nat.card (S ⧸ (σ m).1)) :=
      congrArg (fun g : MaximalSpectrum R → M => ∏' m, g m)
        (funext fun m => congrArg f (hc m))
    _ = _ := σ.tprod_eq (fun n : MaximalSpectrum S => f (Nat.card (S ⧸ n.1)))

/-- The closed-point Euler product. No convergence or continuation is built into this definition. -/
noncomputable def arithmeticEulerProduct (A : Type) [CommRing A] (s : ℂ) : ℂ :=
  ∏' m : MaximalSpectrum A, ((1 : ℂ) - (Nat.card (A ⧸ m.1) : ℂ) ^ (-s))⁻¹

/-- Abstractly isomorphic profinite completions induce identical closed-point Euler products. -/
theorem arithmeticEulerProduct_eq (e : profCompl R ≃+* profCompl S) :
    arithmeticEulerProduct R = arithmeticEulerProduct S := by
  funext s
  exact tprod_normFactors_eq e (fun n => ((1 : ℂ) - (n : ℂ) ^ (-s))⁻¹)

end ProfiniteDomain.ArithmeticInvariants
