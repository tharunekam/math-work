namespace ProfiniteDomain.PointBounds

/-- All points on the first component, together with the points on the second
where b is nonzero, inject into the ambient point set. The argument works for
any two ideals; b is chosen inside the first and outside the second when both
pieces must be nonempty. -/
theorem two_component_open_point_count_le
    {k A F : Type*} [CommRing k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    [Algebra.FiniteType k A] [Finite F] (P Q : Ideal A) (b : A) (hb : b ∈ P) :
    Nat.card ((A ⧸ P) →ₐ[k] F) +
      Nat.card (Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F) ≤ Nat.card (A →ₐ[k] F) := by
  classical
  let X := (A ⧸ P) →ₐ[k] F
  let Y := Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F
  let U := principalOpenPoints (k := k) (K := F) (Ideal.Quotient.mk Q b)
  let i : X → (A →ₐ[k] F) := fun f => f.comp (Ideal.Quotient.mkₐ k P)
  let j : Y → (A →ₐ[k] F) := fun f => (U f).1.comp (Ideal.Quotient.mkₐ k Q)
  have hi : Function.Injective i := by
    intro f g h
    exact Ideal.Quotient.algHom_ext k h
  have hj : Function.Injective j := by
    intro f g h
    apply U.injective
    exact Subtype.ext (Ideal.Quotient.algHom_ext k h)
  have sep (f : X) (g : Y) : i f ≠ j g := by
    intro heq
    have h := DFunLike.congr_fun heq b
    change f (Ideal.Quotient.mk P b) = (U g).1 (Ideal.Quotient.mk Q b) at h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero] at h
    exact (U g).2 h.symm
  have hinj : Function.Injective (Sum.elim i j) := by
    rintro (f | g) (f' | g') heq
    · exact congrArg Sum.inl (hi heq)
    · exact (sep f g' heq).elim
    · exact (sep f' g heq.symm).elim
    · exact congrArg Sum.inr (hj heq)
  letI : Finite (A →ₐ[k] F) := finite_algHom_points
  letI : Finite X := Finite.of_injective i hi
  letI : Finite Y := Finite.of_injective j hj
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective (Sum.elim i j) hinj

end ProfiniteDomain.PointBounds
