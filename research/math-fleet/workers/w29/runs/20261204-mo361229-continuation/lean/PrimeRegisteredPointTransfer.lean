namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229

/-- Morphisms of rings in characteristic p automatically respect the prime subfield. -/
def primeFieldPointsEquiv (p : ℕ) (A F : Type*) [CommRing A] [CommRing F]
    [Algebra (ZMod p) A] [Algebra (ZMod p) F] :
    (A →+* F) ≃ (A →ₐ[ZMod p] F) where
  toFun f := { f with commutes' := fun x =>
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A))
      (algebraMap (ZMod p) F)) x }
  invFun g := g.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finiteType_prime_subfield (p : ℕ) (A : Type*) [CommRing A]
    [Algebra.FiniteType ℤ A] [Algebra (ZMod p) A] : Algebra.FiniteType (ZMod p) A := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
  rw [show (algebraMap (ZMod p) A).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ A from
    Subsingleton.elim _ _]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The registered transfer in characteristic p follows from the single-orbit
estimate on integral affine algebras over the prime subfield. -/
theorem domain_of_prime_periodic_estimate
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharP R p]
    (e : profCompl R ≃+* profCompl S)
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra (ZMod p) A]
      [Algebra.FiniteType (ZMod p) A] (d : ℕ), ringKrullDim A = d →
        ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra (ZMod p) F] [Finite F],
          M ≤ Nat.card F → |(Nat.card (A →ₐ[ZMod p] F) : ℝ) / (Nat.card F : ℝ)^d -
            (FrobeniusCounts.orbitContribution r (Module.finrank (ZMod p) F) : ℝ)| ≤ 1/4) :
    IsDomain S := by
  classical
  have h01 := Reducedness.intCast_eq_iff e 0 1
  simp only [Int.cast_zero, Int.cast_one] at h01
  letI : Nontrivial S := ⟨⟨0, 1, fun h => (zero_ne_one : (0 : R) ≠ 1) (h01.mpr h)⟩⟩
  have hzero := Reducedness.intCast_eq_iff e (p : ℤ) 0
  simp only [Int.cast_natCast, Int.cast_zero] at hzero
  letI : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (hzero.mp (CharP.cast_eq_zero R p))
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra.FiniteType (ZMod p) R := finiteType_prime_subfield p R
  letI : Algebra.FiniteType (ZMod p) S := finiteType_prime_subfield p S
  letI : IsReduced S := Reducedness.reduced_of_completion_equiv_charP p e
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := R)
  letI : m.IsMaximal := hm
  obtain ⟨d, height⟩ := Components.exists_uniform_maxHeight_of_finiteType_field (ZMod p) R
  have hd : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m,
      IsLocalization.AtPrime.ringKrullDim_eq_height m, height m hm] <;> rfl
  apply domain_of_equal_periodic_points (ZMod p) R S d hd (fun P => (components_same_dimension p e P).trans hd)
  · intro F _ _ _
    exact (Nat.card_congr (primeFieldPointsEquiv p R F)).symm.trans
      ((ArithmeticInvariants.finiteFieldPoints_card_eq e F).trans (Nat.card_congr (primeFieldPointsEquiv p S F)))
  · intro A _ _ _ _ hA
    exact period A d hA

end ProfiniteDomain.PrimeEndgame
