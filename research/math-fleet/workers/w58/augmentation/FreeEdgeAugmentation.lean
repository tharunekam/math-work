import Mathlib

namespace MathFleet.W58.FreeEdgeAugmentation

/-- A family of selected pairs with fewer than n incidences per vertex admits
an n-coloring separating each pair. Pair indices may repeat the same pair. -/
theorem separate_pairs {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    {n : ℕ} (hn : 0 < n) (a b : F → E) (hd : ∀ f, a f ≠ b f)
    (hdeg : ∀ e, (Finset.univ.filter (fun f => a f = e ∨ b f = e)).card < n) :
    ∃ c : E → Fin n, ∀ f, c (a f) ≠ c (b f) := by
  classical
  have aux (s : Finset E) : ∃ c : E → Fin n, ∀ f, a f ∈ s → b f ∈ s →
      c (a f) ≠ c (b f) := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨fun _ => ⟨0, hn⟩, by simp⟩
    | @insert e s _ ih =>
        obtain ⟨c, hc⟩ := ih
        let inc : Finset F := Finset.univ.filter (fun f => a f = e ∨ b f = e)
        let partner : F → E := fun f => if a f = e then b f else a f
        let used : Finset (Fin n) := inc.image (fun f => c (partner f))
        have hcard : used.card < n :=
          lt_of_le_of_lt (Finset.card_image_le) (hdeg e)
        obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ used := by
          by_contra! hall
          have heq : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
          exact (lt_irrefl _ hcard)
        refine ⟨fun x => if x = e then k else c x, ?_⟩
        intro f ha hb
        by_cases h₁ : a f = e
        · have h₂ : b f ≠ e := fun h => hd f (h₁.trans h.symm)
          have hf : f ∈ inc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h₁⟩
          have hm : c (b f) ∈ used :=
            Finset.mem_image.mpr ⟨f, hf, by simp [partner, h₁]⟩
          simpa only [if_pos h₁, if_neg h₂] using
            (show k ≠ c (b f) from fun h => hk (h.symm ▸ hm))
        · by_cases h₂ : b f = e
          · have hf : f ∈ inc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h₂⟩
            have hm : c (a f) ∈ used :=
              Finset.mem_image.mpr ⟨f, hf, by simp [partner, h₁]⟩
            simpa only [if_neg h₁, if_pos h₂] using
              (show c (a f) ≠ k from fun h => hk (h ▸ hm))
          · have hA := (Finset.mem_insert.mp ha).resolve_left h₁
            have hB := (Finset.mem_insert.mp hb).resolve_left h₂
            simpa only [if_neg h₁, if_neg h₂] using hc f hA hB
  obtain ⟨c, hc⟩ := aux Finset.univ
  exact ⟨c, fun f => hc f (Finset.mem_univ _) (Finset.mem_univ _)⟩

/-- Color individually admissible additions so that adding any entire color
class leaves every forbidden face incomplete. The degree bound counts actual
host faces incident to each edge, including currently inactive faces. -/
theorem safe_classes {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    {n : ℕ} (hn : 0 < n) (face : F → Finset E) (old free : Finset E)
    (hdeg : ∀ e, (Finset.univ.filter (fun f => e ∈ face f)).card < n)
    (hpair : ∀ f, face f ⊆ old ∪ free → ∃ p q : E,
      p ∈ face f ∧ q ∈ face f ∧ p ∉ old ∧ q ∉ old ∧ p ≠ q) :
    ∃ c : E → Fin n, ∀ i f, ¬ face f ⊆ old ∪ free.filter (fun e => c e = i) := by
  classical
  let active := Finset.univ.filter (fun f => face f ⊆ old ∪ free)
  have eligible (f : active) : face f.1 ⊆ old ∪ free :=
    (Finset.mem_filter.mp f.2).2
  choose a b ha hb hao hbo hne using fun f : active => hpair f.1 (eligible f)
  have hcount (e : E) :
      (Finset.univ.filter (fun f : active => a f = e ∨ b f = e)).card < n := by
    apply lt_of_le_of_lt _ (hdeg e)
    apply Finset.card_le_card_of_injOn (fun f : active => f.1) _ Subtype.val_injective.injOn
    intro f hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hf).2 with he | he
    · exact he ▸ ha f
    · exact he ▸ hb f
  obtain ⟨c, hc⟩ := separate_pairs hn a b hne hcount
  refine ⟨c, ?_⟩
  intro i f h
  have hsub : face f ⊆ old ∪ free := by
    intro e he
    rcases Finset.mem_union.mp (h he) with hO | hF
    · exact Finset.mem_union_left _ hO
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hF).1
  let g : active := ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩
  have hA := (Finset.mem_union.mp (h (ha g))).resolve_left (hao g)
  have hB := (Finset.mem_union.mp (h (hb g))).resolve_left (hbo g)
  exact hc g ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)

/-- The prohibition on each singleton addition supplies two distinct absent
edges on every face that can be completed using the candidate set. -/
theorem color_free_edges {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    {n : ℕ} (hn : 0 < n) (face : F → Finset E) (old free : Finset E)
    (hdeg : ∀ e, (Finset.univ.filter (fun f => e ∈ face f)).card < n)
    (hbase : ∀ f, ¬ face f ⊆ old)
    (hsingle : ∀ e ∈ free, ∀ f, ¬ face f ⊆ insert e old) :
    ∃ c : E → Fin n, ∀ i f, ¬ face f ⊆ old ∪ free.filter (fun e => c e = i) := by
  classical
  apply safe_classes hn face old free hdeg
  intro f hsub
  obtain ⟨p, hp, hpo⟩ : ∃ p ∈ face f, p ∉ old := by
    by_contra! hall
    exact hbase f hall
  have hpf : p ∈ free := (Finset.mem_union.mp (hsub hp)).resolve_left hpo
  obtain ⟨q, hq, hqo⟩ : ∃ q ∈ face f, q ∉ insert p old := by
    by_contra! hall
    exact hsingle p hpf f hall
  refine ⟨p, q, hp, hq, hpo, fun h => hqo (Finset.mem_insert_of_mem h), ?_⟩
  intro h
  exact hqo (Finset.mem_insert.mpr (Or.inl h.symm))

/-- Some feasible class captures at least one n-th of the total weight. -/
theorem weighted_extension {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E]
    {n : ℕ} (hn : 0 < n) (face : F → Finset E) (old free : Finset E) (w : E → ℝ)
    (hdeg : ∀ e, (Finset.univ.filter (fun f => e ∈ face f)).card < n)
    (hbase : ∀ f, ¬ face f ⊆ old)
    (hsingle : ∀ e ∈ free, ∀ f, ¬ face f ⊆ insert e old) :
    ∃ add ⊆ free, (∀ f, ¬ face f ⊆ old ∪ add) ∧
      (∑ e ∈ free, w e) ≤ (n : ℝ) * (∑ e ∈ add, w e) := by
  classical
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨c, hc⟩ := color_free_edges hn face old free hdeg hbase hsingle
  let score : Fin n → ℝ := fun k => ∑ e ∈ free.filter (fun x => c x = k), w e
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) score Finset.univ_nonempty
  refine ⟨free.filter (fun e => c e = k), Finset.filter_subset _ _, hc k, ?_⟩
  calc
    (∑ e ∈ free, w e) = ∑ i : Fin n, score i := (Finset.sum_fiberwise free c w).symm
    _ ≤ ∑ _i : Fin n, score k := Finset.sum_le_sum (fun i hi => hk i hi)
    _ = (n : ℝ) * score k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

#print axioms separate_pairs
#print axioms safe_classes
#print axioms color_free_edges
#print axioms weighted_extension

end MathFleet.W58.FreeEdgeAugmentation
