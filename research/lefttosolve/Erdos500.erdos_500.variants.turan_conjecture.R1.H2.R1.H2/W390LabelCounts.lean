import W390RepresentativeCost

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def labels (c : V → I) (t : LabelTriple V) : LabelTriple I :=
  (c t.1, c t.2.1, c t.2.2)

noncomputable def distinctCells (I : Type*) [Fintype I] : Finset (LabelTriple I) := by
  classical
  exact Finset.univ.filter distinctLabels

noncomputable def labelCell (c : V → I) (p : LabelTriple I) : Finset (LabelTriple V) := by
  classical
  exact Finset.univ.filter (fun t => labels c t = p)

private def asCell (c : V → I) (p : LabelTriple I) (x : ↥(labelCell c p)) :
    Cell c p.1 p.2.1 p.2.2 := by
  have h : labels c x.1 = p := (Finset.mem_filter.mp x.2).2
  exact (⟨x.1.1, congrArg Prod.fst h⟩, ⟨x.1.2.1, congrArg (fun t => t.2.1) h⟩,
    ⟨x.1.2.2, congrArg (fun t => t.2.2) h⟩)

def labelCellEquiv (c : V → I) (p : LabelTriple I) :
    ↥(labelCell c p) ≃ Cell c p.1 p.2.1 p.2.2 :=
  { toFun := asCell c p
    invFun := fun x => ⟨(x.1.1, x.2.1.1, x.2.2.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Prod.ext x.1.property (Prod.ext x.2.1.property x.2.2.property)⟩⟩
    left_inv := fun x => by apply Subtype.ext; rfl
    right_inv := fun x => by rfl }

omit [Fintype I] [DecidableEq V] in
theorem labelCell_card (c : V → I) (p : LabelTriple I) :
    (labelCell c p).card = cellPopulation c p.1 p.2.1 p.2.2 := by
  classical
  calc
    (labelCell c p).card = Fintype.card ↥(labelCell c p) := (Fintype.card_coe _).symm
    _ = Fintype.card (Cell c p.1 p.2.1 p.2.2) := Fintype.card_congr (labelCellEquiv c p)
    _ = _ := by simp only [Cell, Fintype.card_prod, cellPopulation]

omit [Fintype I] [DecidableEq V] in
/-- A table constant on each selected class cell has its natural population weight. -/
theorem sum_cell_constants (c : V → I) (D : Finset (LabelTriple I)) (w : LabelTriple I → ℝ) :
    (∑ t ∈ (Finset.univ : Finset (LabelTriple V)).filter (fun t => labels c t ∈ D),
      w (labels c t)) = ∑ p ∈ D, (cellPopulation c p.1 p.2.1 p.2.2 : ℝ) * w p := by
  classical
  calc
    _ = ∑ t : LabelTriple V, ∑ p ∈ D, if labels c t = p then w p else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : labels c t ∈ D <;> simp [ht]
    _ = ∑ p ∈ D, ∑ t : LabelTriple V, if labels c t = p then w p else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      change (∑ _t ∈ labelCell c p, w p) = _
      simp [labelCell_card]

private noncomputable def pairCover (c : V → I) (order : V → V → V → LabelTriple V) :
    Finset (LabelTriple V) := by
  classical
  exact (Finset.univ : Finset (V × V)).biUnion fun xz =>
    (Finset.univ : Finset (Fiber c (c xz.1))).image fun y => order xz.1 y.1 xz.2

omit [Fintype I] in
private theorem mem_pairCover (c : V → I) (order : V → V → V → LabelTriple V)
    (x y z : V) (same : c y = c x) : order x y z ∈ pairCover c order := by
  classical
  exact Finset.mem_biUnion.mpr ⟨(x,z), Finset.mem_univ _,
    Finset.mem_image.mpr ⟨⟨y,same⟩, Finset.mem_univ _, rfl⟩⟩

omit [Fintype I] in
private theorem pairCover_bound (c : V → I) (order : V → V → V → LabelTriple V)
    (M : ℕ) (hmax : ∀ i, Fintype.card (Fiber c i) ≤ M) :
    (pairCover c order).card ≤ (Fintype.card V)^2 * M := by
  classical
  let row := fun xz : V × V => (Finset.univ : Finset (Fiber c (c xz.1))).image
    (fun y => order xz.1 y.1 xz.2)
  calc
    (pairCover c order).card ≤ ∑ xz : V × V, (row xz).card := Finset.card_biUnion_le
    _ ≤ ∑ _xz : V × V, M := by
      apply Finset.sum_le_sum
      intro xz _
      calc
        (row xz).card ≤ (Finset.univ : Finset (Fiber c (c xz.1))).card := Finset.card_image_le
        _ ≤ M := by simpa only [Finset.card_univ] using hmax (c xz.1)
    _ = _ := by simp [Fintype.card_prod, pow_two]

noncomputable def repeatedChoices (c : V → I) : Finset (LabelTriple V) := by
  classical
  exact Finset.univ.filter (fun t => labels c t ∉ distinctCells I)

/-- The three pairs of coordinate positions each cost at most |V|² times the
largest fiber. Tuples in which more than one pair repeats can occur in more than one cover. -/
theorem repeatedChoices_bound (c : V → I) (M : ℕ) (hmax : ∀ i, Fintype.card (Fiber c i) ≤ M) :
    (repeatedChoices c).card ≤ 3 * ((Fintype.card V)^2 * M) := by
  classical
  let A := pairCover c (fun x y z => (x,y,z))
  let B := pairCover c (fun x y z => (x,z,y))
  let C := pairCover c (fun x y z => (z,x,y))
  have sub : repeatedChoices c ⊆ (A ∪ B) ∪ C := by
    rintro ⟨x,y,z⟩ h
    have hn : ¬ distinctLabels (labels c (x,y,z)) := by
      simpa only [repeatedChoices, distinctCells, Finset.mem_filter, Finset.mem_univ, true_and]
        using h
    by_cases a : c x = c y
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (mem_pairCover c _ x y z a.symm))))
    by_cases b : c x = c z
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (mem_pairCover c _ x z y b.symm))))
    by_cases d : c y = c z
    · exact Finset.mem_union.mpr (Or.inr (mem_pairCover c _ y z x d.symm))
    exact (hn ⟨a,b,d⟩).elim
  have a : A.card ≤ (Fintype.card V)^2 * M := pairCover_bound c _ M hmax
  have b : B.card ≤ (Fintype.card V)^2 * M := pairCover_bound c _ M hmax
  have d : C.card ≤ (Fintype.card V)^2 * M := pairCover_bound c _ M hmax
  have u := Finset.card_union_le A B
  have v := Finset.card_union_le (A ∪ B) C
  have w := Finset.card_le_card sub
  omega

end W390Representatives
