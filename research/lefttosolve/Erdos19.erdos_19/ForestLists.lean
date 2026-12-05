import PendantPairs

open Finset

namespace W64.PairPalette

/-- Two directed edges share an endpoint, irrespective of orientation. -/
def endpointsMeet {E V : Type*} (tail head : E → V) (a b : E) : Prop :=
  tail a = tail b ∨ tail a = head b ∨ head a = tail b ∨ head a = head b

/-- Color a rooted forest from edge lists. Each edge points away from its
root, as witnessed by increasing levels and at most one edge entering any
vertex. A pairwise union bound suffices at each outgoing star. -/
theorem forest_root_lists_coloring {E V C : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq C]
    (P : Finset E) (tail head : E → V) (level : V → ℕ)
    (growth : ∀ e ∈ P, level (tail e) < level (head e))
    (childUnique : Set.InjOn head (P : Set E))
    (fallback : C) (L : E → Finset C)
    (size : ∀ e ∈ P, (P.filter (fun b => head b = tail e)).card < (L e).card)
    (pairUnion : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → tail e = tail f →
      (P.filter (fun a => tail a = tail e ∨ head a = tail e)).card ≤ (L e ∪ L f).card) :
    ∃ c : E → C, (∀ e ∈ P, c e ∈ L e) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → endpointsMeet tail head e f → c e ≠ c f := by
  classical
  let R := endpointsMeet tail head
  have symm : ∀ ⦃a b⦄, R a b → R b a := by
    intro a b rel
    rcases rel with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))
  suffices run : ∀ S : Finset E, S ⊆ P → ∃ c : E → C, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → R e f → c e ≠ c f by
    exact run P Subset.rfl
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih sub
  by_cases empty : S = ∅
  · subst S
    exact ⟨fun _ => fallback, by simp, by simp⟩
  obtain ⟨e, he, upper⟩ := S.exists_max_image (fun a => level (tail a))
    (nonempty_iff_ne_empty.mpr empty)
  let u := tail e
  let T := S.filter (fun a => tail a = u)
  let F := S.filter (fun a => tail a ≠ u)
  have eT : e ∈ T := mem_filter.mpr ⟨he,rfl⟩
  have apart : Disjoint F T := disjoint_left.mpr fun a af at' =>
    (mem_filter.mp af).2 (mem_filter.mp at').2
  have properSub : F ⊂ S := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset _ _, fun eqn => ?_⟩
    exact disjoint_left.mp apart (eqn.symm ▸ he) eT
  have fsub : F ⊆ P := (filter_subset _ _).trans sub
  have tsub : T ⊆ P := (filter_subset _ _).trans sub
  obtain ⟨c, listed, old⟩ := ih F properSub fsub
  let I := F.filter (fun a => head a = u)
  let used := I.image c
  let incident := P.filter (fun a => tail a = u ∨ head a = u)
  have usedCard : used.card ≤ I.card := card_image_le
  have separate : Disjoint T I := disjoint_left.mpr (fun _ ht hi =>
    disjoint_left.mp apart (mem_filter.mp hi).1 ht)
  have inc : T ∪ I ⊆ incident := by
    intro a ha
    rcases mem_union.mp ha with ht | hi
    · exact mem_filter.mpr ⟨tsub ht, Or.inl (mem_filter.mp ht).2⟩
    · exact mem_filter.mpr ⟨fsub (mem_filter.mp hi).1, Or.inr (mem_filter.mp hi).2⟩
  have budget := card_le_card inc
  rw [card_union_of_disjoint separate] at budget
  have hall : PendantHall T (fun _ => ()) L (fun _ => used) := by
    apply pendant_hall_of_pair_unions T (fun _ => ()) L (fun _ => used) (fun _ => incident.card)
    · intro h
      have fs : (pendantFiber T (fun _ => ()) h).card ≤ T.card := card_le_card (filter_subset _ _)
      omega
    · intro a ha
      have subset : I ⊆ P.filter (fun b => head b = tail a) := by
        intro b hb
        exact mem_filter.mpr ⟨fsub (mem_filter.mp hb).1,
          (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm⟩
      exact lt_of_le_of_lt (usedCard.trans (card_le_card subset)) (size a (tsub ha))
    · intro a ha b hb ne _
      have au := (mem_filter.mp ha).2
      have bu := (mem_filter.mp hb).2
      have bnd := pairUnion a (tsub ha) b (tsub hb) ne (au.trans bu.symm)
      simpa only [au] using bnd
  have boundary (a) (ha : a ∈ T) (b) (hb : b ∈ F) (rel : R a b) : c b ∈ used := by
    have au := (mem_filter.mp ha).2
    have bu := (mem_filter.mp hb).2
    have bh : head b = u := by
      rcases rel with h | h | h | h
      · exact (bu (h.symm.trans au)).elim
      · exact h.symm.trans au
      · have up := growth a (tsub ha)
        have down := upper b (mem_filter.mp hb).1
        rw [← h] at down
        change level (head a) ≤ level u at down
        rw [au] at up
        omega
      · have eqn := childUnique (tsub ha) (fsub hb) h
        exact (bu (eqn ▸ au)).elim
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb,bh⟩, rfl⟩
  obtain ⟨d, keep, fresh, proper⟩ := extend_pendant_coloring F T apart (fun _ => ())
    R symm c L (fun _ => used) old (fun _ _ _ _ _ => rfl) boundary hall
  have union : F ∪ T = S := by
    ext a
    simp only [F, T, mem_union, mem_filter]
    tauto
  rw [union] at proper
  refine ⟨d, ?_, proper⟩
  intro a ha
  by_cases at' : a ∈ T
  · exact fresh a at'
  have joined : a ∈ F ∪ T := union.symm ▸ ha
  rw [keep a at']
  exact listed a ((mem_union.mp joined).resolve_right at')

/-- The uniform two-color singleton bound is sufficient for any rooted forest. -/
theorem forest_list_coloring {E V C : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq C]
    (P : Finset E) (tail head : E → V) (level : V → ℕ)
    (growth : ∀ e ∈ P, level (tail e) < level (head e))
    (childUnique : Set.InjOn head (P : Set E))
    (fallback : C) (L : E → Finset C)
    (size : ∀ e ∈ P, 2 ≤ (L e).card)
    (pairUnion : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → tail e = tail f →
      (P.filter (fun a => tail a = tail e ∨ head a = tail e)).card ≤ (L e ∪ L f).card) :
    ∃ c : E → C, (∀ e ∈ P, c e ∈ L e) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → endpointsMeet tail head e f → c e ≠ c f := by
  apply forest_root_lists_coloring P tail head level growth childUnique fallback L _ pairUnion
  intro e he
  have one : (P.filter (fun a => head a = tail e)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact childUnique (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have available := size e he
  omega

end W64.PairPalette
