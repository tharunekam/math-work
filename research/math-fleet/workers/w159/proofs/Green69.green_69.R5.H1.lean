import OMAReductions.R_Green69_green_69_R5
import Mathlib

/-!
Proof of the incidence and rainbow selection lemma in Green's problem 69.
The counting and averaging argument was specified by @julianibarz in reduction R5.
The line multiplicity formula counts every ordered pair in the fiber over its line.
Choosing three distinct vertices per line, exactly six of the twenty-seven possible
color patterns are rainbow. Reordering the retained triples by color preserves all
three two-coordinate projections because a pair of distinct points fixes its line.
-/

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

namespace Green69Fleet

private abbrev Hues := Fin 3 × Fin 3 × Fin 3

private abbrev Colorful (p : Hues) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

private theorem palette_card : Fintype.card {p : Hues // Colorful p} = 6 := by
  decide

/-- Exactly six of the 27 assignments to three distinct vertices are rainbow.
The coloring away from the three vertices is free in both counts. -/
private theorem count_rainbow_at {V : Type*} [Fintype V] [DecidableEq V]
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    9 * ((Finset.univ : Finset (V → Fin 3)).filter fun f =>
      f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c).card =
    2 * Fintype.card (V → Fin 3) := by
  classical
  let U := {v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c}
  let e : (V → Fin 3) ≃ Hues × (U → Fin 3) := {
    toFun := fun f => ((f a, f b, f c), fun v => f v.1)
    invFun := fun p v =>
      if ha : v = a then p.1.1
      else if hb : v = b then p.1.2.1
      else if hc : v = c then p.1.2.2
      else p.2 ⟨v, ha, hb, hc⟩
    left_inv := by
      intro f
      funext v
      dsimp only
      split_ifs <;> simp_all
    right_inv := by
      rintro ⟨⟨i, j, k⟩, g⟩
      apply Prod.ext
      · simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
      · funext v
        simp [v.property.1, v.property.2.1, v.property.2.2]
  }
  let good : {f : V → Fin 3 // f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c} ≃
      {p : Hues // Colorful p} × (U → Fin 3) := {
    toFun := fun f => (⟨(e f.val).1, f.property⟩, (e f.val).2)
    invFun := fun p => ⟨e.symm (p.1.val, p.2), by
      change Colorful (e (e.symm (p.1.val, p.2))).1
      rw [e.apply_symm_apply]
      exact p.1.property⟩
    left_inv := by
      intro f
      apply Subtype.ext
      exact e.symm_apply_apply f.val
    right_inv := by
      intro p
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (e.apply_symm_apply (p.1.val, p.2))
      · change (e (e.symm (p.1.val, p.2))).2 = p.2
        rw [e.apply_symm_apply]
  }
  have all_count := Fintype.card_congr e
  have good_count := Fintype.card_congr good
  have total : Fintype.card Hues = 27 := by decide
  rw [Fintype.card_prod, total] at all_count
  rw [Fintype.card_prod, palette_card] at good_count
  rw [← Fintype.card_subtype, good_count, all_count]
  omega

/-- Some three-coloring makes at least two ninths of a finite family of
ordered triples rainbow, counting each member of the family separately. -/
theorem exists_rainbow_coloring {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (s : Finset T) (x y z : T → V)
    (h : ∀ t ∈ s, x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) :
    ∃ c : V → Fin 3, 2 * s.card ≤ 9 * (s.filter fun t =>
      c (x t) ≠ c (y t) ∧ c (x t) ≠ c (z t) ∧ c (y t) ≠ c (z t)).card := by
  classical
  let rainbow (c : V → Fin 3) (t : T) : Prop :=
    c (x t) ≠ c (y t) ∧ c (x t) ≠ c (z t) ∧ c (y t) ≠ c (z t)
  change ∃ c : V → Fin 3, 2 * s.card ≤ 9 * (s.filter (rainbow c)).card
  have swap : (∑ c : V → Fin 3, (s.filter (rainbow c)).card) =
      ∑ t ∈ s, ((Finset.univ : Finset (V → Fin 3)).filter fun c => rainbow c t).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have avg : (∑ c : V → Fin 3, 9 * (s.filter (rainbow c)).card) =
       ∑ _ : V → Fin 3, 2 * s.card := by
    rw [← Finset.mul_sum, swap, Finset.mul_sum]
    calc
      _ = ∑ _ ∈ s, 2 * Fintype.card (V → Fin 3) := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hxy, hxz, hyz⟩ := h t ht
        exact count_rainbow_at (x t) (y t) (z t) hxy hxz hyz
      _ = _ := by simp [Nat.mul_comm, Nat.mul_assoc]
  by_contra! hn
  have strict : (∑ c : V → Fin 3, 9 * (s.filter (rainbow c)).card) <
      ∑ _ : V → Fin 3, 2 * s.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hn c)
  exact (Nat.ne_of_lt strict) avg

end Green69Fleet

/-!
The parent reduction of @julianibarz chooses one triple from each rich line.
We retain enough information about each representative to allow every permutation
of its vertices. In particular, any two vertices recover the original line.
-/

namespace Green69Fleet

open scoped Finset

private abbrev Plane := ℝ × ℝ

private theorem injective_three {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem rich_line_representative (A : Finset Plane) (L : AffineSubspace ℝ Plane)
    (hL : L ∈ Green69.tripleLines A) :
    ∃ f : Fin 3 → ↥A, Function.Injective f ∧
      (∀ i, (f i).val ∈ L) ∧
      ∀ i j, i ≠ j → line[ℝ, (f i).val, (f j).val] = L := by
  classical
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzline, rfl⟩ := hL
  let f : Fin 3 → ↥A := ![⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩]
  have hf : Function.Injective f := by
    apply injective_three
    · intro h
      exact hxy (congrArg Subtype.val h)
    · intro h
      exact hzx (congrArg Subtype.val h).symm
    · intro h
      exact hzy (congrArg Subtype.val h).symm
  let S : Set Plane := {z, x, y}
  have hs : Collinear ℝ S := collinear_insert_of_mem_affineSpan_pair hzline
  have hmem : ∀ i, (f i).val ∈ S := by
    intro i
    fin_cases i <;> simp [f,S]
  have hl : line[ℝ, x, y] = affineSpan ℝ S :=
    hs.affineSpan_eq_of_ne (p₁ := x) (p₂ := y) (by simp [S]) (by simp [S]) hxy
  refine ⟨f, hf, ?_, ?_⟩
  · intro i
    rw [hl]
    exact subset_affineSpan ℝ S (hmem i)
  · intro i j hij
    rw [hl]
    apply hs.affineSpan_eq_of_ne (hmem i) (hmem j)
    exact fun h => hij (hf (Subtype.ext h))

open scoped Classical in
theorem tripartite_selection (A : Finset Plane) (hf : (Green69.tripleLines A).Finite)
    (average : ∀ x y z : ↥hf.toFinset → ↥A,
      (∀ l, x l ≠ y l ∧ x l ≠ z l ∧ y l ≠ z l) →
      ∃ c : ↥A → Fin 3, 2 * Fintype.card ↥hf.toFinset ≤
        9 * ((Finset.univ : Finset ↥hf.toFinset).filter fun l =>
          c (x l) ≠ c (y l) ∧ c (x l) ≠ c (z l) ∧ c (y l) ≠ c (z l)).card) :
    ∃ A₁ A₂ A₃ : Finset Plane, ∃ T : Finset (Plane × Plane × Plane),
      A₁ ⊆ A ∧ A₂ ⊆ A ∧ A₃ ⊆ A ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
      T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) ∧
      2 * (Green69.tripleLines A).ncard ≤ 9 * T.card ∧
      (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) ∧
      (∀ a b c₁ c₂, (a,b,c₁) ∈ T → (a,b,c₂) ∈ T → c₁ = c₂) ∧
      (∀ a b₁ b₂ c, (a,b₁,c) ∈ T → (a,b₂,c) ∈ T → b₁ = b₂) ∧
      (∀ a₁ a₂ b c, (a₁,b,c) ∈ T → (a₂,b,c) ∈ T → a₁ = a₂) := by
  classical
  let I := ↥hf.toFinset
  choose f injf memf linef using fun l : I =>
    rich_line_representative A l.val (hf.mem_toFinset.mp l.property)
  obtain ⟨color, hcount⟩ := average (fun l => f l 0) (fun l => f l 1) (fun l => f l 2)
    (fun l => ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (injf l h),
      fun h => (by decide : (0 : Fin 3) ≠ 2) (injf l h),
      fun h => (by decide : (1 : Fin 3) ≠ 2) (injf l h)⟩)
  let good : Finset I := Finset.univ.filter fun l =>
    color (f l 0) ≠ color (f l 1) ∧ color (f l 0) ≠ color (f l 2) ∧ color (f l 1) ≠ color (f l 2)
  let J := ↥good
  have injColor (j : J) : Function.Injective (fun i => color (f j.val i)) := by
    obtain ⟨h01,h02,h12⟩ := (Finset.mem_filter.mp j.property).2
    exact injective_three h01 h02 h12
  let e (j : J) : Fin 3 ≃ Fin 3 :=
    Equiv.ofBijective (fun i => color (f j.val i)) ⟨injColor j, Finite.surjective_of_injective (injColor j)⟩
  let vertex (j : J) (i : Fin 3) : ↥A := f j.val ((e j).symm i)
  have hcolor (j : J) (i : Fin 3) : color (vertex j i) = i := (e j).apply_symm_apply i
  have hline (j : J) {i k : Fin 3} (hik : i ≠ k) :
      line[ℝ, (vertex j i).val, (vertex j k).val] = j.val.val :=
    linef j.val _ _ (fun h => hik ((e j).symm.injective h))
  have recover {j l : J} {i k : Fin 3} (hik : i ≠ k)
      (hi : (vertex j i).val = (vertex l i).val) (hk : (vertex j k).val = (vertex l k).val) : j = l := by
    apply Subtype.ext
    apply Subtype.ext
    calc
      j.val.val = line[ℝ, (vertex j i).val, (vertex j k).val] := (hline j hik).symm
      _ = line[ℝ, (vertex l i).val, (vertex l k).val] := by rw [hi,hk]
      _ = l.val.val := hline l hik
  let side (i : Fin 3) : Finset Plane := Finset.univ.image fun j : J => (vertex j i).val
  have vmem (j : J) (i : Fin 3) : (vertex j i).val ∈ side i :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have ssub (i : Fin 3) : side i ⊆ A := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (vertex j i).property
  have sdis {i k : Fin 3} (hik : i ≠ k) : Disjoint (side i) (side k) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hq
    exact hik ((hcolor j i).symm.trans ((congrArg color (Subtype.ext (hj.trans hl.symm))).trans (hcolor l k)))
  let row (j : J) : Plane × Plane × Plane := ((vertex j 0).val, (vertex j 1).val, (vertex j 2).val)
  let T := (Finset.univ : Finset J).image row
  have eqrow {a b d : Plane} (ht : (a,b,d) ∈ T) :
      ∃ j : J, a = (vertex j 0).val ∧ b = (vertex j 1).val ∧ d = (vertex j 2).val := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
    exact ⟨j, (congrArg Prod.fst hj).symm, (congrArg (fun p => p.2.1) hj).symm,
      (congrArg (fun p => p.2.2) hj).symm⟩
  have rowinj : Function.Injective row := by
    intro j l h
    exact recover (i := 0) (k := 1) (by decide) (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
  have cardT : T.card = good.card := by
    rw [show T = Finset.univ.image row from rfl, Finset.card_image_of_injOn rowinj.injOn, Finset.card_univ]
    exact Fintype.card_coe _
  refine ⟨side 0, side 1, side 2, T, ssub 0, ssub 1, ssub 2, sdis (by decide), sdis (by decide),
    sdis (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b,d⟩ ht
    obtain ⟨j,rfl,rfl,rfl⟩ := eqrow ht
    exact Finset.mem_product.mpr ⟨vmem j 0, Finset.mem_product.mpr ⟨vmem j 1, vmem j 2⟩⟩
  · rw [cardT, Set.ncard_eq_toFinset_card _ hf]
    simpa only [Fintype.card_coe] using hcount
  · rintro ⟨a,b,d⟩ ht
    obtain ⟨j,rfl,rfl,rfl⟩ := eqrow ht
    rw [hline j (by decide : (0 : Fin 3) ≠ 1)]
    exact memf j.val _
  · intro a b d₁ d₂ h₁ h₂
    obtain ⟨i,ia,ib,id⟩ := eqrow h₁
    obtain ⟨j,ja,jb,jd⟩ := eqrow h₂
    obtain rfl := recover (i := 0) (k := 1) (by decide) (ia.symm.trans ja) (ib.symm.trans jb)
    exact id.trans jd.symm
  · intro a b₁ b₂ d h₁ h₂
    obtain ⟨i,ia,ib,id⟩ := eqrow h₁
    obtain ⟨j,ja,jb,jd⟩ := eqrow h₂
    obtain rfl := recover (i := 0) (k := 2) (by decide) (ia.symm.trans ja) (id.symm.trans jd)
    exact ib.trans jb.symm
  · intro a₁ a₂ b d h₁ h₂
    obtain ⟨i,ia,ib,id⟩ := eqrow h₁
    obtain ⟨j,ja,jb,jd⟩ := eqrow h₂
    obtain rfl := recover (i := 1) (k := 2) (by decide) (ib.symm.trans jb) (id.symm.trans jd)
    exact ia.trans ja.symm

end Green69Fleet

/-- The 3-rich-line count and optimal first-moment tripartite extraction from reduction R5. -/
theorem OMA.solution : OMA.R_Green69_green_69_R5.H1 := by
  classical
  intro k hk A hA
  obtain ⟨hf, hl, hu⟩ := Green69Fleet.line_multiplicity_bounds k hk A hA
  refine ⟨hf, hl, hu, Green69Fleet.tripartite_selection A hf ?_⟩
  intro x y z h
  simpa only [Finset.card_univ] using Green69Fleet.exists_rainbow_coloring
    (Finset.univ : Finset ↥hf.toFinset) x y z (fun l _ => h l)
