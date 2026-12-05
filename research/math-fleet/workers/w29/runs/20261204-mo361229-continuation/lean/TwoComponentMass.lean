module

public import RealPointMass
public import ArithmeticFiberQuotients
public import NormalizedOpenDimension

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

noncomputable def pointWeight (A : Type) [CommRing A] (d : ℕ) (t : ℝ)
    (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.asIdeal) : ℝ) ^ (-((d : ℝ) + t))

/-- Restriction of a closed point along a quotient preserves its residue field. -/
noncomputable def quotientPointResidue (A : Type) [CommRing A] (I : Ideal A)
    (m : MaximalSpectrum (A ⧸ I)) :
    (A ⧸ ((quotientClosedPointsEquiv A I m).1.asIdeal)) ≃+* ((A ⧸ I) ⧸ m.asIdeal) :=
  RingEquiv.ofBijective (Ideal.quotientMap m.asIdeal (Ideal.Quotient.mk I) le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective⟩

/-- A component and the part of a second component away from an element
vanishing on the first inject disjointly into the closed points. Both maps
preserve the actual residue fields and hence the Dirichlet weight. -/
theorem two_component_sum_le (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (P Q : Ideal A) (a : A) (ha : a ∈ P) (d : ℕ) (t : ℝ)
    (hs : Summable (pointWeight A d t)) :
    (∑' m, pointWeight (A ⧸ P) d t m) +
      (∑' m, pointWeight (Localization.Away (Ideal.Quotient.mk Q a)) d t m) ≤
      ∑' m, pointWeight A d t m := by
  let B := A ⧸ Q
  let b := Ideal.Quotient.mk Q a
  let C := Localization.Away b
  letI : Algebra.FiniteType ℤ B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk Q).toIntAlgHom Ideal.Quotient.mk_surjective
  let l := fun m : MaximalSpectrum (A ⧸ P) => (quotientClosedPointsEquiv A P m).1
  let u := closedPointsLocalizedEquiv B b
  let r := fun m : MaximalSpectrum C => (quotientClosedPointsEquiv A Q (u m).1).1
  have hl : Function.Injective l := Subtype.val_injective.comp (quotientClosedPointsEquiv A P).injective
  have hr : Function.Injective r :=
    (Subtype.val_injective.comp (quotientClosedPointsEquiv A Q).injective).comp
      (Subtype.val_injective.comp u.injective)
  have hsep (x : MaximalSpectrum (A ⧸ P)) (y : MaximalSpectrum C) : l x ≠ r y := by
    intro h
    have hx : a ∈ (l x).asIdeal := (quotientClosedPointsEquiv A P x).2 ha
    rw [h] at hx
    exact (u y).2 hx
  let j := Sum.elim l r
  have hj : Function.Injective j := by
    rintro (x | y) (x' | y') h
    · exact congrArg Sum.inl (hl h)
    · exact (hsep x y' h).elim
    · exact (hsep x' y h.symm).elim
    · exact congrArg Sum.inr (hr h)
  let w := pointWeight A d t
  have hle := tsum_comp_le_tsum_of_inj hs
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) hj
  have hsum : tsum (w ∘ j) = (∑' x, w (l x)) + ∑' y, w (r y) :=
    Summable.tsum_sum (f := w ∘ j) (hs.comp_injective hl) (hs.comp_injective hr)
  have hlw (x : MaximalSpectrum (A ⧸ P)) : w (l x) = pointWeight (A ⧸ P) d t x := by
    unfold w pointWeight
    rw [Nat.card_congr (quotientPointResidue A P x).toEquiv]
  have hrw (y : MaximalSpectrum C) : w (r y) = pointWeight C d t y := by
    unfold w pointWeight
    rw [Nat.card_congr ((quotientPointResidue A Q (u y).1).trans (localizedResidueEquiv B b y)).toEquiv]
  rw [tsum_congr hlw, tsum_congr hrw] at hsum
  exact hsum.symm.le.trans hle

/-- Matching on a common integer open preserves the whole real-axis family
at each exponent. -/
theorem normalizedMass_integer_open_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (d : ℕ) :
    normalizedMass (Localization.Away (z : R)) d = normalizedMass (Localization.Away (z : S)) d := by
  obtain ⟨σ, hσ⟩ := exists_matching_away e z
  let a := closedPointsLocalizedEquiv R (z : R)
  let b := closedPointsLocalizedEquiv S (z : S)
  let τ := (a.trans σ).trans b.symm
  funext t
  change tsum (pointWeight _ d t) / _ = tsum (pointWeight _ d t) / _
  congr 1
  calc
    _ = ∑' r : MaximalSpectrum (Localization.Away (z : R)),
          pointWeight (Localization.Away (z : S)) d t (τ r) := by
      apply tsum_congr
      intro r
      obtain ⟨g⟩ := (hσ (a r)).2
      have hsrc := Nat.card_congr (localizedResidueEquiv R (z : R) r).toEquiv
      have htgt := Nat.card_congr (localizedResidueEquiv S (z : S) (τ r)).toEquiv
      have hm : Nat.card (R ⧸ (a r).1.1) = Nat.card (S ⧸ (b (τ r)).1.1) := by
        rw [show b (τ r) = σ (a r) from b.apply_symm_apply _]
        exact Nat.card_congr g.toEquiv
      unfold pointWeight
      rw [hsrc.symm.trans (hm.trans htgt)]
    _ = _ := τ.tsum_eq (pointWeight (Localization.Away (z : S)) d t)

/-- A positive leading mass already supplies the eventual convergence needed
for comparison of the series. -/
theorem eventually_summable_of_positive_mass (A : Type) [CommRing A] (d : ℕ)
    {c : ℝ} (hc : 0 < c) (h : Tendsto (normalizedMass A d) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A d t) := by
  filter_upwards [h.eventually (eventually_gt_nhds hc)] with t ht
  by_contra hn
  change 0 < tsum (pointWeight A d t) / _ at ht
  simp [tsum_eq_zero_of_not_summable hn] at ht

/-- Each disjoint piece contributes one to the lower leading coefficient. -/
theorem two_component_mass_lower (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (P Q : Ideal A) (a : A) (ha : a ∈ P) (d : ℕ)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A d t))
    (hp : Tendsto (normalizedMass (A ⧸ P) d) (𝓝[>] 0) (𝓝 1))
    (hq : Tendsto (normalizedMass (Localization.Away (Ideal.Quotient.mk Q a)) d) (𝓝[>] 0) (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 - ε < normalizedMass A d t := by
  intro ε hε
  have hlt := (hp.add hq).eventually (eventually_gt_nhds (show 2 - ε < (1 : ℝ) + 1 by linarith))
  filter_upwards [hlt, hs, self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t hlt hst h0 h1
  have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div (show 0 < t from h0)).mpr h1.le)
  apply hlt.trans_le
  change tsum (pointWeight _ d t) / _ + tsum (pointWeight _ d t) / _ ≤ tsum (pointWeight _ d t) / _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (two_component_sum_le A P Q a ha d t hst) hlog

/-- For reduced rings, order one on the ambient and on the two domain pieces
forces the unique minimal prime to be zero. -/
theorem isDomain_of_component_mass (A : Type) [CommRing A] [Nontrivial A]
    [Algebra.FiniteType ℤ A] [IsReduced A] (d : ℕ)
    (hA : Tendsto (normalizedMass A d) (𝓝[>] 0) (𝓝 1))
    (hclosed : ∀ P : minimalPrimes A, Tendsto (normalizedMass (A ⧸ P.1) d) (𝓝[>] 0) (𝓝 1))
    (hopen : ∀ (Q : minimalPrimes A) (a : A), a ∉ Q.1 →
      Tendsto (normalizedMass (Localization.Away (Ideal.Quotient.mk Q.1 a)) d) (𝓝[>] 0) (𝓝 1)) :
    IsDomain A := by
  classical
  obtain ⟨Q⟩ := Ideal.nonempty_minimalPrimes (show (⊥ : Ideal A) ≠ ⊤ from bot_ne_top)
  apply (isDomain_iff_reduced_one_component A).2
  refine ⟨inferInstance, Nat.card_eq_one_iff_exists.mpr ⟨Q, fun P => ?_⟩⟩
  by_contra hPQ
  have hn : ¬ P.1 ≤ Q.1 := fun hle => hPQ (Subtype.ext
    (le_antisymm hle (Q.property.2 ⟨P.property.1.1, bot_le⟩ hle)))
  obtain ⟨a, haP, haQ⟩ : ∃ a : A, a ∈ P.1 ∧ a ∉ Q.1 := by
    by_contra! h
    exact hn fun a ha => h a ha
  have hlow := two_component_mass_lower A P.1 Q.1 a haP d
    (eventually_summable_of_positive_mass A d zero_lt_one hA) (hclosed P) (hopen Q a haQ)
    (1 / 4) (by norm_num)
  have hup := hA.eventually (eventually_lt_nhds (show (1 : ℝ) < 3 / 2 by norm_num))
  obtain ⟨t, ht, ht'⟩ := (hlow.and hup).exists
  linarith

end ProfiniteDomain.TwoComponentMass
