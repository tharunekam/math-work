import OMAReductions.R_Green69_green_69_R5

open scoped Finset Classical BigOperators

namespace Green69Fleet

private abbrev CountPoint := ℝ × ℝ
private abbrev CountLine := AffineSubspace ℝ CountPoint

private def pairLine (p : CountPoint × CountPoint) : CountLine :=
  line[ℝ, p.1, p.2]

private noncomputable def countedPairs (A : Finset CountPoint) : Finset (CountPoint × CountPoint) :=
  (A ×ˢ A).filter fun p =>
    p.1 ≠ p.2 ∧ ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]

private theorem image_pairLine (A : Finset CountPoint) :
    (((countedPairs A).image pairLine : Finset CountLine) : Set CountLine) =
      Green69.tripleLines A := by
  classical
  ext L
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hmem, hne, z, hz, hzx, hzy, hline⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    exact ⟨x, hx, y, hy, z, hz, hne, hzx, hzy, hline, rfl⟩
  · rintro ⟨x, hx, y, hy, z, hz, hne, hzx, hzy, hline, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne, z, hz, hzx, hzy, hline⟩, rfl⟩

private theorem third_in_large_set {S : Finset CountPoint} (hS : 3 ≤ S.card)
    {x y : CountPoint} (hxy : x ≠ y) : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  classical
  by_contra h
  have hsub : S ⊆ ({x, y} : Finset CountPoint) := by
    intro z hz
    by_cases hx : z = x
    · simp [hx]
    by_cases hy : z = y
    · simp [hy]
    exact (h ⟨z, hz, hx, hy⟩).elim
  have hcard := Finset.card_le_card hsub
  have htwo : ({x, y} : Finset CountPoint).card = 2 := by simp [hxy]
  omega

/-- Count the ordered distinct pairs on a single rich line. -/
private theorem line_fiber_bounds {k : ℕ} {A : Finset CountPoint}
    (hA : Green69.AtMostOnLine k A) {L : CountLine} (hL : L ∈ Green69.tripleLines A) :
    6 ≤ ((countedPairs A).filter fun p => pairLine p = L).card ∧
      ((countedPairs A).filter fun p => pairLine p = L).card ≤ k * (k - 1) := by
  classical
  obtain ⟨u, hu, v, hv, t, ht, huv, htu, htv, htl, rfl⟩ := hL
  let S := A.filter fun p => p ∈ line[ℝ, u, v]
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, left_mem_affineSpan_pair ℝ _ _⟩
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, right_mem_affineSpan_pair ℝ _ _⟩
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, htl⟩
  have hthree : 3 ≤ S.card :=
    Finset.two_lt_card_iff.mpr ⟨u, v, t, huS, hvS, htS, huv, htu.symm, htv.symm⟩
  have hcol : Collinear ℝ (S : Set CountPoint) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨u, v -ᵥ u, ?_⟩
    intro p hp
    have hpL : p ∈ line[ℝ, u, v] := (Finset.mem_filter.mp (show p ∈ S from hp)).2
    obtain ⟨c, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
    exact ⟨c, by simp [AffineMap.lineMap_apply]⟩
  have hsize : S.card ≤ k := hA S (Finset.filter_subset _ _) hcol
  have hfiber :
      ((countedPairs A).filter fun p => pairLine p = line[ℝ, u, v]) = S.offDiag := by
    ext p
    rcases p with ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨hP, hEq⟩ := Finset.mem_filter.mp h
      obtain ⟨hmem, hne, _⟩ := Finset.mem_filter.mp hP
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
      change line[ℝ, x, y] = line[ℝ, u, v] at hEq
      apply Finset.mem_offDiag.mpr
      exact ⟨Finset.mem_filter.mpr ⟨hx, hEq ▸ left_mem_affineSpan_pair ℝ x y⟩,
        Finset.mem_filter.mpr ⟨hy, hEq ▸ right_mem_affineSpan_pair ℝ x y⟩, hne⟩
    · intro h
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp h
      obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hyL⟩ := Finset.mem_filter.mp hy
      have hEq : line[ℝ, x, y] = line[ℝ, u, v] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hne
      obtain ⟨z, hz, hzx, hzy⟩ := third_in_large_set hthree hne
      obtain ⟨hzA, hzL⟩ := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyA⟩,
        hne, z, hzA, hzx, hzy, ?_⟩, hEq⟩
      rwa [hEq]
  rw [hfiber, Finset.offDiag_card, ← Nat.mul_sub_one]
  exact ⟨Nat.mul_le_mul hthree (by omega : 2 ≤ S.card - 1),
    Nat.mul_le_mul hsize (Nat.sub_le_sub_right hsize 1)⟩

/-- Six ordered pairs per rich line, and at most `k * (k - 1)` per line. -/
theorem line_multiplicity_bounds (k : ℕ) (_hk : 3 ≤ k) (A : Finset (ℝ × ℝ))
    (hA : Green69.AtMostOnLine k A) :
    (Green69.tripleLines A).Finite ∧
    6 * (Green69.tripleLines A).ncard ≤ Green69.numPairsWithThird A ∧
    Green69.numPairsWithThird A ≤ k * (k - 1) * (Green69.tripleLines A).ncard := by
  classical
  let P := countedPairs A
  let I := P.image pairLine
  have hI : (I : Set CountLine) = Green69.tripleLines A := image_pairLine A
  have hfin : (Green69.tripleLines A).Finite := hI ▸ I.finite_toSet
  have hcard : (Green69.tripleLines A).ncard = I.card := by rw [← hI, Set.ncard_coe_finset]
  have hmaps : (P : Set (CountPoint × CountPoint)).MapsTo pairLine (I : Set CountLine) :=
    fun _ hp => Finset.mem_image_of_mem _ hp
  have hsum : P.card = ∑ L ∈ I, (P.filter fun p => pairLine p = L).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hb (L) (h : L ∈ I) :
      6 ≤ (P.filter fun p => pairLine p = L).card ∧
        (P.filter fun p => pairLine p = L).card ≤ k * (k - 1) := by
    apply line_fiber_bounds hA
    rw [← hI]
    exact h
  refine ⟨hfin, ?_, ?_⟩ <;> rw [hcard]
  · change 6 * I.card ≤ P.card
    calc
      6 * I.card = ∑ _L ∈ I, (6 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ L ∈ I, (P.filter fun p => pairLine p = L).card :=
        Finset.sum_le_sum fun L h => (hb L h).1
      _ = P.card := hsum.symm
  · change P.card ≤ k * (k - 1) * I.card
    calc
      P.card = ∑ L ∈ I, (P.filter fun p => pairLine p = L).card := hsum
      _ ≤ ∑ _L ∈ I, k * (k - 1) :=
        Finset.sum_le_sum fun L h => (hb L h).2
      _ = k * (k - 1) * I.card := by simp [Nat.mul_comm]

end Green69Fleet
