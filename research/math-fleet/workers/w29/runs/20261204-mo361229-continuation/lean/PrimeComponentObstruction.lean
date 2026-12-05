namespace ProfiniteDomain.PrimeEndgame

open FrobeniusCounts

/-- A single positive orbit on every integral variety of a given dimension
rules out two distinct minimal components on an equidimensional reduced target
with the same finite-field point counts as an integral source. -/
theorem domain_of_equal_periodic_points
    (k R S : Type) [Field k] [Finite k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    [IsDomain R] [Nontrivial S] [IsReduced S] (d : ℕ) (hd : ringKrullDim R = d)
    (dims : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (same : ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      Nat.card (R →ₐ[k] F) = Nat.card (S →ₐ[k] F))
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
      ringKrullDim A = d → ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ,
        ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
          (orbitContribution r (Module.finrank k F) : ℝ)| ≤ 1/4) : IsDomain S := by
  classical
  apply (RealPointMass.isDomain_iff_reduced_one_component S).2
  obtain ⟨P⟩ : Nonempty (minimalPrimes S) := Ideal.nonempty_minimalPrimes bot_ne_top
  refine ⟨inferInstance, Nat.card_eq_one_iff_exists.mpr ⟨P, ?_⟩⟩
  intro Q
  by_contra hne
  have hPQ : ¬ P.1 ≤ Q.1 := by
    intro hpq
    apply hne
    exact Subtype.ext (le_antisymm (Q.property.2 ⟨P.property.1.1, bot_le⟩ hpq) hpq)
  obtain ⟨b, hbP, hbQ⟩ : ∃ b : S, b ∈ P.1 ∧ b ∉ Q.1 := by
    by_contra! h
    exact hPQ h
  letI : P.1.IsPrime := P.property.1.1
  letI : Q.1.IsPrime := Q.property.1.1
  let c := Ideal.Quotient.mk Q.1 b
  have hc : c ≠ 0 := fun h => hbQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let T := Localization.Away c
  letI : IsDomain T := IsLocalization.Away.isDomain T hc
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (R := k) (S := S ⧸ Q.1) (A := T) inferInstance inferInstance
  obtain ⟨r, hr, U, hU⟩ := period R hd
  obtain ⟨s, hs, V, hV⟩ := period (S ⧸ P.1) (dims P)
  obtain ⟨t, ht, W, hW⟩ := period T
    ((PointBounds.ringKrullDim_away_eq_of_affine_domain k (S ⧸ Q.1) c hc).trans (dims Q))
  let N := max 1 (max U (max V W))
  obtain ⟨n, hn, gap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  obtain ⟨F, iF, aF, finF, hdeg, hsize⟩ := FiniteExtensions.exists_extension k n hpos
  letI : Field F := iF
  letI : Algebra k F := aF
  letI : Finite F := finF
  have hlarge : N ≤ Nat.card F := by
    rw [hsize]
    letI := Fintype.ofFinite k
    have hcard : 1 < Nat.card k := by simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := k))
    exact hn.trans (Nat.lt_pow_self hcard).le
  have hu := hU F (((le_max_left U _).trans (le_max_right 1 _)).trans hlarge)
  have hv := hV F ((((le_max_left V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  have hw := hW F ((((le_max_right V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  rw [hdeg, same F] at hu
  rw [hdeg] at hv hw
  have hsplit := PointBounds.two_component_open_point_count_le (k := k) (F := F) P.1 Q.1 b hbP
  have hsplit' : (Nat.card ((S ⧸ P.1) →ₐ[k] F) : ℝ) + Nat.card (T →ₐ[k] F) ≤
      Nat.card (S →ₐ[k] F) := by exact_mod_cast hsplit
  have sep := div_le_div_of_nonneg_right hsplit' (show 0 ≤ (Nat.card F : ℝ)^d by positivity)
  rw [add_div] at sep
  have gap' : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast gap
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1, (abs_le.mp hw).1]

end ProfiniteDomain.PrimeEndgame
