import OMAStatements.S_mo_361229

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ProfiniteDomain.ClosedPointDegree

theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (MvPolynomial.X i))
  apply Finite.of_injective restriction
  intro f h he
  have hc : f.comp g = h.comp g := MvPolynomial.algHom_ext fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p

end ProfiniteDomain.ClosedPointDegree

namespace ProfiniteDomain.ConstantFieldPoints

section Restriction

variable {k E A F : Type*} [CommRing k] [CommRing E] [CommRing A] [CommRing F]
    [Algebra k E] [Algebra k A] [Algebra k F]

/-- Points whose restriction to the constant algebra is the chosen embedding. -/
abbrev constantPointFiber (ι : E →ₐ[k] A) (η : E →ₐ[k] F) :=
  {f : A →ₐ[k] F // f.comp ι = η}

/-- Actual points decompose into their actual restrictions to the constant algebra. -/
def pointRestrictionEquiv (ι : E →ₐ[k] A) :
    (A →ₐ[k] F) ≃ Σ η : E →ₐ[k] F, constantPointFiber ι η :=
  (Equiv.sigmaFiberEquiv fun f : A →ₐ[k] F => f.comp ι).symm

theorem natCard_points_eq_sum_fibers (ι : E →ₐ[k] A)
    [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)] :
    Nat.card (A →ₐ[k] F) =
      ∑ η : E →ₐ[k] F, Nat.card (constantPointFiber ι η) := by
  classical
  rw [Nat.card_congr (pointRestrictionEquiv ι), Nat.card_sigma]

/-- A restriction fiber is exactly the point set over the corresponding scalar structure. -/
def constantPointFiberEquiv
    [Algebra E A] [Algebra E F] [IsScalarTower k E A] [IsScalarTower k E F] :
    constantPointFiber (IsScalarTower.toAlgHom k E A) (IsScalarTower.toAlgHom k E F) ≃
      (A →ₐ[E] F) where
  toFun f :=
    { f.1.toRingHom with
      commutes' := fun x => DFunLike.congr_fun f.2 x }
  invFun g := ⟨g.restrictScalars k, by ext x; exact g.commutes x⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    rfl
  right_inv g := by
    ext x
    rfl

/-- Uniform errors on all constant-embedding fibers add with their exact multiplicity. -/
theorem relative_error_le_embedding_count
    (ι : E →ₐ[k] A) [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)]
    (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(Nat.card (A →ₐ[k] F) : ℝ) / Q - Nat.card (E →ₐ[k] F)| ≤
      Nat.card (E →ₐ[k] F) * ε := by
  classical
  have hcard : (Nat.card (A →ₐ[k] F) : ℝ) =
      ∑ η : E →ₐ[k] F, (Nat.card (constantPointFiber ι η) : ℝ) := by
    exact_mod_cast natCard_points_eq_sum_fibers (F := F) ι
  calc
    _ = |∑ η : E →ₐ[k] F, ((Nat.card (constantPointFiber ι η) : ℝ) / Q - 1)| := by
      rw [hcard]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card]
    _ ≤ ∑ η : E →ₐ[k] F, |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _η : E →ₐ[k] F, ε := Finset.sum_le_sum fun η _ => hfiber η
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card]

end Restriction

/-- The multiplicity of constant embeddings is periodic in the extension degree. -/
theorem natCard_constantEmbeddings
    (k E F : Type*) [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Finite F] :
    Nat.card (E →ₐ[k] F) =
      if Module.finrank k E ∣ Module.finrank k F then Module.finrank k E else 0 := by
  classical
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd h
  · let : IsEmpty (E →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty

/-- An extension with the wrong degree has no points on any algebra containing the constants. -/
theorem isEmpty_points_of_finrank_not_dvd
    {k E A F : Type*} [Field k] [Field E] [CommRing A] [Field F]
    [Algebra k E] [Algebra k A] [Algebra k F] [Finite F]
    (ι : E →ₐ[k] A) (h : ¬ Module.finrank k E ∣ Module.finrank k F) :
    IsEmpty (A →ₐ[k] F) :=
  ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f.comp ι⟩)⟩

/-- The periodic leading coefficient and the exact uniform error for actual algebra points. -/
theorem relative_error_periodic_of_fiber_bounds
    {k E A F : Type*} [Field k] [Field E] [CommRing A] [Field F]
    [Algebra k E] [Algebra k A] [Algebra k F]
    [Finite E] [Finite F] [Algebra.FiniteType k A]
    (ι : E →ₐ[k] A) (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(Nat.card (A →ₐ[k] F) : ℝ) / Q -
        (if Module.finrank k E ∣ Module.finrank k F
         then (Module.finrank k E : ℝ) else 0)| ≤
      (if Module.finrank k E ∣ Module.finrank k F
       then (Module.finrank k E : ℝ) else 0) * ε := by
  classical
  let : Finite (A →ₐ[k] F) := ProfiniteDomain.ClosedPointDegree.finite_algHom k A F
  have h := relative_error_le_embedding_count ι Q ε hfiber
  rw [natCard_constantEmbeddings k E F] at h
  split_ifs at h ⊢ <;> simpa using h

end ProfiniteDomain.ConstantFieldPoints

namespace ProfiniteDomain.ConstantFieldPoints

/-- A single uniform point estimate over the full constants controls every restriction
fiber, including all algebra structures on the target finite field. -/
theorem periodic_threshold_of_constant_field
    (k E A : Type) [Field k] [Field E] [CommRing A] [Finite k] [Finite E]
    [Algebra k E] [Algebra k A] [Algebra E A] [IsScalarTower k E A]
    [Algebra.FiniteType k A] (d : ℕ)
    (hgeom : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (A →ₐ[E] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
      |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
        (if Module.finrank k E ∣ Module.finrank k F then (Module.finrank k E : ℝ) else 0)| ≤ ε := by
  classical
  let r : ℝ := Module.finrank k E
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast (Module.finrank_pos (R := k) (M := E))
  let δ := ε / r
  have hδ : 0 < δ := div_pos hε hr
  obtain ⟨M, hM⟩ := hgeom δ hδ
  refine ⟨M, ?_⟩
  intro F _ _ _ hF
  let ι := IsScalarTower.toAlgHom k E A
  have fibers (η : E →ₐ[k] F) :
      |(Nat.card (constantPointFiber ι η) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ δ := by
    letI : Algebra E F := η.toRingHom.toAlgebra
    letI : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun x => (η.commutes x).symm
    have heq : IsScalarTower.toAlgHom k E F = η := AlgHom.ext fun _ => rfl
    have hc := Nat.card_congr (constantPointFiberEquiv (k := k) (E := E) (A := A) (F := F))
    rw [heq] at hc
    simpa only [ι, hc] using hM F hF
  apply (relative_error_periodic_of_fiber_bounds ι ((Nat.card F : ℝ)^d) δ fibers).trans
  split_ifs
  · change r * (ε / r) ≤ ε
    exact le_of_eq (by field_simp)
  · simpa using hε.le

end ProfiniteDomain.ConstantFieldPoints

#print axioms ProfiniteDomain.ConstantFieldPoints.periodic_threshold_of_constant_field
