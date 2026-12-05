namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

universe u
noncomputable section

/-- The irreducibility of the generic scaled section follows from the primitive
model and geometric irreducibility of its function field. The first primitive
coordinate parametrizes the line. All remaining coordinates are cut by the
Bertini construction. -/
theorem exists_generic_plane_of_primitive_model
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsGeometricallyIrreducible k K] {n : ℕ}
    (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))) := by
  classical
  have hfg : (⊤ : IntermediateField k K).FG :=
    IntermediateField.fg_def.mpr ⟨_, (Set.finite_range t).union (Set.finite_singleton y), hgen⟩
  let idx : Option (Fin n ⊕ PEmpty.{u+1}) → Fin (n + 1) :=
    fun o => o.elim 0 (Sum.elim Fin.succ PEmpty.elim)
  let back : Fin (n + 1) → Option (Fin n ⊕ PEmpty.{u+1}) :=
    Fin.cases none (fun i => some (Sum.inl i))
  have hleft : Function.LeftInverse back idx := by
    intro o
    cases o with
    | none => rfl
    | some z =>
      cases z with
      | inl i => rfl
      | inr a => exact a.elim
  let tail : Fin n → K := fun j => t j.succ
  let w : PEmpty.{u+1} → K := PEmpty.elim
  have hind : AlgebraicIndependent k
      (fun o : Option (Fin n ⊕ PEmpty.{u+1}) => o.elim (t 0) (Sum.elim tail w)) := by
    convert ht.comp idx hleft.injective using 1
    funext o
    cases o with
    | none => rfl
    | some z =>
      cases z with
      | inl i => rfl
      | inr a => exact a.elim
  obtain ⟨E, L, _, _, _, _, _, _, _, _, p, hpind, hpgen, hgeo, hLgen, hfree,
    hparam, _, hrel⟩ :=
    Algebra.exists_isGeometricallyIrreducible_genericLine_with_pureTranscendence
      k K hfg n (t 0) tail w hind
  have hτ : Transcendental E (algebraMap K L (t 0)) := hfree.transcendental none
  exact ⟨E, inferInstance, inferInstance, p, hpind, hpgen,
    genericLine_absolutelyIrreducible_of_primitive_model t ht y P hP hker hder hgen
      p hpind hpgen hLgen hparam hrel hτ⟩

/-- For a geometrically irreducible function field, a single primitive
hypersurface model and a single absolutely irreducible generic plane section
can be chosen simultaneously. -/
theorem exists_primitive_model_with_generic_plane
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))) := by
  obtain ⟨n, t, y, P, ht, hP, hker, hder, hgen⟩ :=
    Field.exists_primitive_hypersurface_model k K hz
  exact ⟨n, t, y, P, ht, hP, hker, hder, hgen,
    exists_generic_plane_of_primitive_model t ht y P hP hker hder hgen⟩

/-- Apply the large-field estimate for a single generic plane section to
the actual section furnished by the primitive-model Bertini theorem. -/
theorem exists_monic_quotient_point_threshold_of_primitive_model
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsGeometricallyIrreducible k K] {n : ℕ}
    (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨E, _, _, p, hind, hgenerate, hirr⟩ :=
    exists_generic_plane_of_primitive_model t ht y P hP hker hder hgen
  exact exists_monic_quotient_point_threshold_of_generic_plane P hP p hind hgenerate hirr hε

/-- A positive-transcendence-degree geometrically irreducible function field
has a single primitive hypersurface model whose point-count thresholds work
for every tolerance and every finite target field. -/
theorem exists_primitive_model_with_point_threshold
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F],
        M ≤ Nat.card F →
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨n, t, y, P, ht, hP, hker, hder, hgen⟩ :=
    Field.exists_primitive_hypersurface_model k K hz
  exact ⟨n, t, y, P, ht, hP, hker, hder, hgen, fun _ hε =>
    exists_monic_quotient_point_threshold_of_primitive_model t ht y P hP hker hder hgen hε⟩

end
end ProfiniteDomain.PointBounds
