import OMAStatements.S_mo_361229


namespace ProfiniteDomain.PointBounds

variable {k A K : Type*} [CommRing k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]

theorem finite_algHom_points [Algebra.FiniteType k A] [Finite K] : Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let values (f : A →ₐ[k] K) (i : s) := f i.1
  apply Finite.of_injective values
  intro f g h
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun h ⟨x, hx⟩

/-- Maps from a principal closed subscheme are exactly the points where its
defining element vanishes. -/
noncomputable def principalClosedPoints (a : A) :
    ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a = 0} := by
  let I := Ideal.span ({a} : Set A)
  have kill (f : A →ₐ[k] K) (ha : f a = 0) : ∀ x ∈ I, f x = 0 := by
    have hker : I ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr <| by
      intro x hx
      obtain rfl : x = a := hx
      exact ha
    exact fun x hx => hker hx
  let incl (f : (A ⧸ I) →ₐ[k] K) : {f : A →ₐ[k] K // f a = 0} :=
    ⟨f.comp (Ideal.Quotient.mkₐ k I), by
      change f (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a)), map_zero]⟩
  exact
    { toFun := incl
      invFun := fun f => Ideal.Quotient.liftₐ I f.1 (kill f.1 f.2)
      left_inv := fun f => Ideal.Quotient.algHom_ext k (Ideal.Quotient.liftₐ_comp _ _ _)
      right_inv := fun f => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _) }

/-- Maps from a principal open are exactly the field-valued points where its
defining element is nonzero. -/
noncomputable def principalOpenPoints (a : A) :
    (Localization.Away a →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a ≠ 0} := by
  let L := Localization.Away a
  let restrict (f : L →ₐ[k] K) : {f : A →ₐ[k] K // f a ≠ 0} :=
    ⟨f.comp (Algebra.algHom k A L), ((IsLocalization.Away.algebraMap_isUnit (S := L) a).map
      f.toRingHom).ne_zero⟩
  let extend (f : {g : A →ₐ[k] K // g a ≠ 0}) : L →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom a (isUnit_iff_ne_zero.mpr f.2)
  have hr (f : {g : A →ₐ[k] K // g a ≠ 0}) : (restrict (extend f)).1 = f.1 := by
    apply AlgHom.ext
    intro x
    exact IsLocalization.Away.lift_eq a (g := f.1.toRingHom) (isUnit_iff_ne_zero.mpr f.2) x
  exact
    { toFun := restrict
      invFun := extend
      left_inv := fun f => IsLocalization.algHom_ext (Submonoid.powers a) (hr (restrict f))
      right_inv := fun f => Subtype.ext (hr f) }

/-- The field-valued points split exactly into a principal closed part and its open complement. -/
noncomputable def principalPointPartition (a : A) :
    (((A ⧸ Ideal.span {a}) →ₐ[k] K) ⊕ (Localization.Away a →ₐ[k] K)) ≃ (A →ₐ[k] K) := by
  classical
  exact (Equiv.sumCongr (principalClosedPoints a) (principalOpenPoints a)).trans
    (Equiv.sumCompl (fun f : A →ₐ[k] K => f a = 0))

theorem point_count_open_add_closed (a : A) [Algebra.FiniteType k A] [Finite K] :
    Nat.card (A →ₐ[k] K) =
      Nat.card ((A ⧸ Ideal.span {a}) →ₐ[k] K) + Nat.card (Localization.Away a →ₐ[k] K) := by
  let : Finite (A →ₐ[k] K) := finite_algHom_points
  let : Finite ((A ⧸ Ideal.span {a}) →ₐ[k] K) :=
    Finite.of_injective (principalClosedPoints a) (principalClosedPoints a).injective
  let : Finite (Localization.Away a →ₐ[k] K) :=
    Finite.of_injective (principalOpenPoints a) (principalOpenPoints a).injective
  exact (Nat.card_congr (principalPointPartition a).symm).trans Nat.card_sum

end ProfiniteDomain.PointBounds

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

namespace ProfiniteDomain.FrobeniusCounts

/-- The number of fixed points on one orbit of length r under the nth power. -/
def orbitContribution (r n : ℕ) : ℕ := if r ∣ n then r else 0

/-- At arbitrarily large degrees, two nonempty Frobenius orbits have at least
one more fixed point than a single orbit of any given size. Hence a lower
point bound from two disjoint components already contradicts a one-orbit
source, without estimating the intersections of all target components. -/
theorem two_orbits_exceed_one (r s t N : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∃ n : ℕ, N ≤ n ∧ orbitContribution r n < orbitContribution s n + orbitContribution t n := by
  by_cases h : r ∣ s
  · let n := (N + 1) * (r * s * t)
    have hprod : 0 < r * s * t := Nat.mul_pos (Nat.mul_pos hr hs) ht
    have hn : N + 1 ≤ n := Nat.le_mul_of_pos_right _ hprod
    have hd : r * s * t ∣ n := dvd_mul_left _ _
    have dr : r ∣ n := (dvd_mul_right r s).trans ((dvd_mul_right (r * s) t).trans hd)
    have ds : s ∣ n := (dvd_mul_left s r).trans ((dvd_mul_right (r * s) t).trans hd)
    have dt : t ∣ n := (dvd_mul_left t (r * s)).trans hd
    refine ⟨n, by omega, ?_⟩
    simp only [orbitContribution, if_pos dr, if_pos ds, if_pos dt]
    have := Nat.le_of_dvd hs h
    omega
  · let k := (N + 1) * (r * s)
    have hk : N + 1 ≤ k := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hs)
    have hd : r * s ∣ k := dvd_mul_left _ _
    have dr : r ∣ k := (dvd_mul_right r s).trans hd
    have ds : s ∣ k := (dvd_mul_left s r).trans hd
    have dr' : ¬ r ∣ s + k := fun hx => h ((Nat.dvd_add_iff_left dr).mpr hx)
    have ds' : s ∣ s + k := dvd_add (dvd_refl _) ds
    refine ⟨s + k, by omega, ?_⟩
    simp only [orbitContribution, if_neg dr', if_pos ds']
    omega

/-- Uniform errors of less than one third for two disjoint source pieces and
the ambient count are incompatible with a single-orbit leading coefficient. -/
theorem no_two_orbit_point_bounds
    (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (X Y Z : ℕ → ℝ) (N : ℕ)
    (separate : ∀ n, N ≤ n → Y n + Z n ≤ X n)
    (hx : ∀ n, N ≤ n → |X n - orbitContribution r n| < 1 / 3)
    (hy : ∀ n, N ≤ n → |Y n - orbitContribution s n| < 1 / 3)
    (hz : ∀ n, N ≤ n → |Z n - orbitContribution t n| < 1 / 3) : False := by
  obtain ⟨n, hn, hgap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have gap : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast hgap
  have hu := (abs_lt.mp (hx n hn)).2
  have hv := (abs_lt.mp (hy n hn)).1
  have hw := (abs_lt.mp (hz n hn)).1
  linarith [separate n hn]

end ProfiniteDomain.FrobeniusCounts

#print axioms ProfiniteDomain.FrobeniusCounts.two_orbits_exceed_one
#print axioms ProfiniteDomain.FrobeniusCounts.no_two_orbit_point_bounds
#print axioms ProfiniteDomain.PointBounds.two_component_open_point_count_le
