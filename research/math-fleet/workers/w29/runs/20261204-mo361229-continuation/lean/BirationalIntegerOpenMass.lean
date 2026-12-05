namespace ProfiniteDomain.TwoComponentMass

open FiniteProductMass RealPointMass Filter Topology

/-- A ring isomorphism transports convergence of the exact closed-point series. -/
theorem summable_weight_of_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (d : ℕ) (t : ℝ) (h : Summable (pointWeight B d t)) : Summable (pointWeight A d t) := by
  apply (h.comp_injective (closedEquiv e).injective).congr
  intro m
  unfold pointWeight
  rw [Nat.card_congr (Ideal.quotientEquiv m.asIdeal (closedEquiv e m).asIdeal e rfl).toEquiv]
  rfl

/-- Two birational arithmetic models of the same dimension have matching leading
mass on a common integer open once their principal boundaries become negligible. -/
theorem exists_integer_open_mass_of_common_chart
    (boundary : ∀ (T : Type) [CommRing T] [Algebra.FiniteType ℤ T] (D : ℕ),
      ringKrullDim T + 1 ≤ (D : WithBot ℕ∞) → ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (m : T)) D t)) ∧
        Tendsto (normalizedMass (Localization.Away (m : T)) D) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (transfer : ∀ {X Y : Type} [CommRing X] [CommRing Y] [Algebra.FiniteType ℤ X] [Algebra.FiniteType ℤ Y]
      (a : X) (b : Y), (Localization.Away a ≃+* Localization.Away b) → ∀ d : ℕ,
      Tendsto (normalizedMass X d) (𝓝[>] (0 : ℝ)) (𝓝 1) →
      Tendsto (normalizedMass (X ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Y ⧸ Ideal.span {b}) d t)) →
      Tendsto (normalizedMass (Y ⧸ Ideal.span {b}) d) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      Tendsto (normalizedMass Y d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] (D : ℕ)
    (hdA : ringKrullDim A = D) (hdB : ringKrullDim B = D)
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (massA : ∀ w : ℤ, w ≠ 0 →
      Tendsto (normalizedMass (Localization.Away (w : A)) D) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : B)) D) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let U := A ⧸ Ideal.span {a}
  let V := B ⧸ Ideal.span {b}
  have hft (X : Type) [CommRing X] (I : Ideal X) [Algebra.FiniteType ℤ X] :
      @Algebra.FiniteType ℤ (X ⧸ I) _ _ (Ring.toIntAlgebra _) := by
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType ℤ U := hft A _
  letI : Algebra.FiniteType ℤ V := hft B _
  have hU : ringKrullDim U + 1 ≤ (D : WithBot ℕ∞) :=
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero ha)).trans hdA.le
  have hV : ringKrullDim V + 1 ≤ (D : WithBot ℕ∞) :=
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hb)).trans hdB.le
  obtain ⟨r,hr,hu⟩ := boundary U D hU
  obtain ⟨s,hs,hv⟩ := boundary V D hV
  let w := r*s
  have hw : w ≠ 0 := mul_ne_zero hr hs
  let X := Localization.Away (w : A)
  let Y := Localization.Away (w : B)
  have rebase (T : Type) [CommRing T] (α β : Algebra ℤ T) (h : @Algebra.FiniteType ℤ T _ _ α) :
      @Algebra.FiniteType ℤ T _ _ β := by
    cases Subsingleton.elim α β
    exact h
  have ftX : Algebra.FiniteType ℤ X := Algebra.FiniteType.trans (R := ℤ) (S := A) (A := X) inferInstance inferInstance
  have ftY : Algebra.FiniteType ℤ Y := Algebra.FiniteType.trans (R := ℤ) (S := B) (A := Y) inferInstance inferInstance
  let a' := algebraMap A X a
  let b' := algebraMap B Y b
  let ex := Spreading.principal_boundary_integer_open A a w
  let ey := Spreading.principal_boundary_integer_open B b w
  let eopen := ((Spreading.principal_open_integer_open A a w).trans (Spreading.integerOpenCongr e w)).trans
    (Spreading.principal_open_integer_open B b w).symm
  obtain ⟨_,huz⟩ := hu w (dvd_mul_right r s)
  obtain ⟨hvs,hvz⟩ := hv w (dvd_mul_left s r)
  refine ⟨w,hw,@transfer X Y _ _ (rebase X _ _ ftX) (rebase Y _ _ ftY) a' b' eopen D (massA w hw) ?_ ?_ ?_⟩
  · rw [normalizedMass_congr ex D]
    exact huz
  · filter_upwards [hvs] with t ht
    exact summable_weight_of_equiv ey D t ht
  · rw [normalizedMass_congr ey D]
    exact hvz

end ProfiniteDomain.TwoComponentMass
