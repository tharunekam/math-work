namespace MathFleetColorCover

universe u_next

/-- An optimal finite coloring cannot omit a color after independent recoloring. -/
theorem full_neighborhood_cover
    {V : Type u_next} (G : SimpleGraph V) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
      ∃ j : V, ∀ b : Fin k, b ≠ a →
        ∃ x : V, x ∈ G.neighborSet j ∧ c x = b := by
  classical
  intro c a
  by_contra hmiss
  have havailable :
      ∀ j : V, ∃ b : Fin k,
        b ≠ a ∧ ∀ x : V, x ∈ G.neighborSet j → c x ≠ b := by
    intro j
    by_contra hnone
    apply hmiss
    refine ⟨j, ?_⟩
    intro b hb
    by_contra hnohit
    apply hnone
    refine ⟨b, hb, ?_⟩
    intro x hx hcx
    exact hnohit ⟨x, hx, hcx⟩
  let d : V → Fin k := fun j => Classical.choose (havailable j)
  have hda (j : V) : d j ≠ a := (Classical.choose_spec (havailable j)).1
  have hd (j x : V) (hx : x ∈ G.neighborSet j) : c x ≠ d j :=
    (Classical.choose_spec (havailable j)).2 x hx
  let recolor : V → Fin k := fun x => if c x = a then d x else c x
  have hvalid : ∀ {x y : V}, G.Adj x y → recolor x ≠ recolor y := by
    intro x y hxy
    by_cases hx : c x = a
    · by_cases hy : c y = a
      · exact ((c.valid hxy) (hx.trans hy.symm)).elim
      · simpa only [recolor, if_pos hx, if_neg hy] using
          (hd x y (show y ∈ G.neighborSet x from hxy)).symm
    · by_cases hy : c y = a
      · simpa only [recolor, if_neg hx, if_pos hy] using
          hd y x (show x ∈ G.neighborSet y from hxy.symm)
      · simpa only [recolor, if_neg hx, if_neg hy] using c.valid hxy
  let C : G.Coloring (Fin k) := SimpleGraph.Coloring.mk recolor hvalid
  have hsurj : Function.Surjective C :=
    (SimpleGraph.chromaticNumber_eq_iff_forall_surjective
      (show G.Colorable k from ⟨c⟩)).mp hchromatic C
  obtain ⟨x, hx⟩ := hsurj a
  change recolor x = a at hx
  by_cases hc : c x = a
  · exact hda x (by simpa only [recolor, if_pos hc] using hx)
  · exact hc (by simpa only [recolor, if_neg hc] using hx)

/-- Full-neighborhood cloning raises a finite positive chromatic number by one. -/
theorem full_neighborhood_extension
    {V : Type u_next} (G : SimpleGraph V) {k : ℕ}
    (hk : 0 < k) (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (extension G (fun v : V => G.neighborSet v)).chromaticNumber =
      (k : ℕ∞) + 1 := by
  have hc : G.Colorable k :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp hchromatic.le
  exact (chromaticNumber_eq_succ_iff G (fun v : V => G.neighborSet v) hk hc).mpr
    (full_neighborhood_cover G hchromatic)

/-- Palette-explicit cover condition used by the already checked extension theorem. -/
def Covers {V : Type u_next} {J : Type*}
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) : Prop :=
  ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
    ∃ j : J, ∀ b : Fin k, b ≠ a →
      ∃ x : V, x ∈ I j ∧ c x = b

/-- Reindexing a cover along a surjection retains all witnesses. -/
theorem covers_reindex
    {V : Type u_next} {J L : Type*} (G : SimpleGraph V)
    (I : J → Set V) {k : ℕ} (hI : Covers G I k)
    (f : L → J) (hf : Function.Surjective f) :
    Covers G (fun l => I (f l)) k := by
  intro c a
  obtain ⟨j, hj⟩ := hI c a
  obtain ⟨l, rfl⟩ := hf j
  exact ⟨l, hj⟩

/-- Every finite triangle-free graph of exact chromatic number k has a finite independent cover. -/
theorem exists_finite_independent_cover
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : Fin (Fintype.card V) → Set V,
      (∀ j, G.IsIndepSet (I j)) ∧ Covers G I k := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨fun j => G.neighborSet (e j), ?_, ?_⟩
  · intro j
    exact G.isIndepSet_neighborSet_of_triangleFree hG (e j)
  · exact covers_reindex G (fun v : V => G.neighborSet v)
      (full_neighborhood_cover G hchromatic) e e.surjective

/-- Candidate independent-cover cardinalities, with the palette retained as a parameter. -/
def coverSizes {V : Type u_next} (G : SimpleGraph V) (k : ℕ) : Set ℕ :=
  {m | ∃ I : Fin m → Set V, (∀ j, G.IsIndepSet (I j)) ∧ Covers G I k}

/-- The least independent-cover cardinality; attainment requires a nonemptiness proof. -/
noncomputable def tau {V : Type u_next} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf (coverSizes G k)

/-- Nonemptiness prevents the empty-infimum convention from masquerading as a zero cover. -/
theorem coverSizes_nonempty
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (coverSizes G k).Nonempty :=
  ⟨Fintype.card V, exists_finite_independent_cover G hG hchromatic⟩

/-- The independent-cover minimum is attained for a finite triangle-free exact-chromatic base. -/
theorem tau_attained
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : Fin (tau G k) → Set V,
      (∀ j, G.IsIndepSet (I j)) ∧ Covers G I k :=
  Nat.sInf_mem (coverSizes_nonempty G hG hchromatic)

/-- Every explicit independent cover is an upper bound for the attained minimum. -/
theorem tau_le_of_cover
    {V : Type u_next} (G : SimpleGraph V) {k m : ℕ}
    (I : Fin m → Set V) (hI : ∀ j, G.IsIndepSet (I j)) (hc : Covers G I k) :
    tau G k ≤ m :=
  Nat.sInf_le ⟨I, hI, hc⟩

/-- Full-neighborhood cloning gives the finite, non-asymptotic cover bound. -/
theorem tau_le_card
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    tau G k ≤ Fintype.card V := by
  obtain ⟨I, hI, hc⟩ := exists_finite_independent_cover G hG hchromatic
  exact tau_le_of_cover G I hI hc

end MathFleetColorCover
