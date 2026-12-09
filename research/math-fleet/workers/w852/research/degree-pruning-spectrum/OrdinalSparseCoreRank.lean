import DegreePruning

/-! Least transfinite sparse ranks outside a stable degree core. -/

namespace DegreePruning

open Cardinal Ordinal Set
open scoped Cardinal

variable {V : Type}

/-- A core can sustain every pruning stage by its internal neighborhoods. -/
def CoreStable (κ : Cardinal) (N : V → Set V) (C : Set V) : Prop :=
  ∀ v ∈ C, κ ≤ #(N v ∩ C : Set V)

/-- Outside the core, only neighbors in the core or of equal or greater
ordinal rank count toward the small-neighborhood condition. -/
def CoreSparse (κ : Cardinal) (N : V → Set V) (C : Set V)
    (f : V → Ordinal) : Prop :=
  ∀ v ∉ C, #(N v ∩ (C ∪ {w | f v ≤ f w}) : Set V) < κ

theorem core_in_all_layers {κ : Cardinal} {N : V → Set V} {C : Set V}
    (stable : CoreStable κ N C) (a : Ordinal) :
    C ⊆ layer κ N Set.univ a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [zero_layer]; exact Set.subset_univ C
  | add_one a ih =>
    intro v hv
    rw [successor_layer]
    exact ⟨ih hv, (stable v hv).trans
      (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right _ ih))⟩
  | limit a lim ih =>
    intro v hv
    rw [limit_layer κ N Set.univ lim, Set.mem_iInter]
    exact fun b => ih b.val b.property hv

/-- Any sparse ordinal rank is a pointwise upper bound on survival
outside its proposed core. No regularity assumption on κ is needed. -/
theorem layer_subset_of_core_sparse {κ : Cardinal} {N : V → Set V}
    {C : Set V} {f : V → Ordinal} (sparse : CoreSparse κ N C f)
    (a : Ordinal) : ∀ v ∈ layer κ N Set.univ a, v ∈ C ∨ a ≤ f v := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro v _
    exact Or.inr bot_le
  | add_one a ih =>
    intro v mem
    by_cases vc : v ∈ C
    · exact Or.inl vc
    refine Or.inr ?_
    by_contra! short
    have le : f v ≤ a := Order.lt_succ_iff.mp short
    rw [successor_layer] at mem
    change v ∈ layer κ N Set.univ a ∧
      κ ≤ #(N v ∩ layer κ N Set.univ a : Set V) at mem
    have cover : N v ∩ layer κ N Set.univ a ⊆
        N v ∩ (C ∪ {w | f v ≤ f w}) := by
      intro w hw
      exact ⟨hw.1, (ih w hw.2).elim Or.inl (fun h => Or.inr (le.trans h))⟩
    exact (sparse v vc).not_ge (mem.2.trans (Cardinal.mk_le_mk_of_subset cover))
  | limit a lim ih =>
    intro v mem
    by_cases vc : v ∈ C
    · exact Or.inl vc
    refine Or.inr ?_
    by_contra! short
    have b : f v + 1 < a := lim.succ_lt short
    have old := antitone_layer κ N Set.univ b.le mem
    rcases ih _ b v old with c | h
    · exact vc c
    · exact (not_le_of_gt (Order.lt_succ (f v))) h

/-- A stable core equipped with a sparse rank is the actual eventual core. -/
theorem core_is_layer_at_rank_bound {κ : Cardinal} {N : V → Set V}
    {C : Set V} {f : V → Ordinal} (stable : CoreStable κ N C)
    (sparse : CoreSparse κ N C f) :
    layer κ N Set.univ (⨆ v, f v + 1) = C := by
  apply Set.Subset.antisymm _ (core_in_all_layers stable _)
  intro v hv
  rcases layer_subset_of_core_sparse sparse _ v hv with vc | le
  · exact vc
  · have next := Ordinal.le_iSup (fun w => f w + 1) v
    exact ((not_lt_of_ge (next.trans le)) (Order.lt_succ (f v))).elim

private theorem last_stage_of_first_loss (κ : Cardinal) (N : V → Set V)
    (v : V) (t : Ordinal) :
    v ∉ layer κ N Set.univ t →
    (∀ b < t, v ∈ layer κ N Set.univ b) →
    ∃ r : Ordinal, v ∈ layer κ N Set.univ r ∧
      v ∉ layer κ N Set.univ (r + 1) := by
  induction t using Ordinal.limitRecOn with
  | zero =>
    intro missing _
    exact (missing (by rw [zero_layer]; exact Set.mem_univ v)).elim
  | add_one r _ =>
    intro missing earlier
    exact ⟨r, earlier r (Order.lt_succ r), missing⟩
  | limit t lim _ =>
    intro missing earlier
    apply False.elim
    apply missing
    rw [limit_layer κ N Set.univ lim, Set.mem_iInter]
    exact fun b => earlier b.val b.property

/-- The last surviving stage gives the least sparse ordinal rank on the
complement of a stable core, and the exact survival profile. -/
theorem least_core_sparse_rank {κ : Cardinal} {N : V → Set V} {C : Set V}
    (stable : CoreStable κ N C) (t : Ordinal)
    (endpoint : layer κ N Set.univ t = C) :
    ∃ f : V → Ordinal, CoreSparse κ N C f ∧
      (∀ a v, v ∈ layer κ N Set.univ a ↔ v ∈ C ∨ a ≤ f v) ∧
      ∀ g, CoreSparse κ N C g → ∀ v ∉ C, f v ≤ g v := by
  classical
  have last (v : V) (hv : v ∉ C) : ∃ r : Ordinal,
      v ∈ layer κ N Set.univ r ∧ v ∉ layer κ N Set.univ (r+1) := by
    let B := {a : Ordinal | v ∉ layer κ N Set.univ a}
    have witness : t ∈ B := by
      change v ∉ layer κ N Set.univ t
      rw [endpoint]
      exact hv
    obtain ⟨b, hb, least⟩ := wellFounded_lt.has_min B ⟨t,witness⟩
    apply last_stage_of_first_loss κ N v b hb
    intro a ha
    by_contra miss
    exact least a miss ha
  let f (v : V) : Ordinal := if h : v ∈ C then 0 else (last v h).choose
  have spec (v : V) (h : v ∉ C) :
      v ∈ layer κ N Set.univ (f v) ∧
        v ∉ layer κ N Set.univ (f v + 1) := by
    simpa only [f, dif_neg h] using (last v h).choose_spec
  have profile (a : Ordinal) (v : V) :
      v ∈ layer κ N Set.univ a ↔ v ∈ C ∨ a ≤ f v := by
    by_cases hv : v ∈ C
    · exact iff_of_true (core_in_all_layers stable a hv) (Or.inl hv)
    · constructor
      · intro mem
        refine Or.inr ?_
        by_contra! short
        exact (spec v hv).2
          (antitone_layer κ N Set.univ (Order.succ_le_of_lt short) mem)
      · rintro (h | h)
        · exact (hv h).elim
        · exact antitone_layer κ N Set.univ h (spec v hv).1
  have sparse : CoreSparse κ N C f := by
    intro v hv
    have eq : C ∪ {w | f v ≤ f w} = layer κ N Set.univ (f v) := by
      ext w
      exact (profile (f v) w).symm
    rw [eq]
    apply lt_of_not_ge
    intro big
    apply (spec v hv).2
    rw [successor_layer]
    exact ⟨(spec v hv).1,big⟩
  refine ⟨f,sparse,profile,?_⟩
  intro g sg v hv
  exact (layer_subset_of_core_sparse sg (f v) v (spec v hv).1).resolve_left hv

end DegreePruning

#print axioms DegreePruning.core_in_all_layers
#print axioms DegreePruning.layer_subset_of_core_sparse
#print axioms DegreePruning.core_is_layer_at_rank_bound
#print axioms DegreePruning.least_core_sparse_rank
