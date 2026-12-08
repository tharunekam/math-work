import PruningRealization
import FiniteNeighbors

/-! Sharp cardinal restrictions on nonempty rayless degree-pruning trajectories. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

variable {V : Type}

def ExhaustsAt (κ : Cardinal) (N : V → Set V) (δ : Ordinal) : Prop :=
  layer κ N Set.univ δ = ∅ ∧ ∀ a < δ, (layer κ N Set.univ a).Nonempty

theorem loses_vertex {κ : Cardinal} (hi : ℵ₀ ≤ κ) (G : SimpleGraph V)
    (hr : ¬ OrdinalRay.HasRay G) (S : Set V) (hn : S.Nonempty) :
    ∃ v ∈ S, v ∉ step κ G.neighborSet S := by
  obtain ⟨x,hx,hfin⟩ := OrdinalRay.finite_neighbors_in_every_part G hr S hn
  have small : #(G.neighborSet x ∩ S : Set V) < ℵ₀ :=
    Cardinal.lt_aleph0_iff_set_finite.mpr (by simpa only [Set.inter_comm] using hfin)
  exact ⟨x,hx,fun h => small.not_ge (hi.trans h.2)⟩

theorem degree_bound_empty {κ μ : Cardinal} (hi : ℵ₀ ≤ κ) (hm : ℵ₀ ≤ μ) (G : SimpleGraph V)
    (hr : ¬ OrdinalRay.HasRay G) (deg : ∀ x, #(G.neighborSet x) ≤ μ) :
    layer κ G.neighborSet Set.univ (Order.succ μ).ord = ∅ := by
  let S := layer κ G.neighborSet Set.univ (Order.succ μ).ord
  have fixed : step κ G.neighborSet S = S := bounded_degree_fixed κ μ hm G.neighborSet deg _
  by_contra notempty
  obtain ⟨v,hv,drop⟩ := loses_vertex hi G hr S (Set.nonempty_iff_ne_empty.mpr notempty)
  exact drop (fixed.symm ▸ hv)

theorem vertex_bound {κ : Cardinal} (hi : ℵ₀ ≤ κ) (G : SimpleGraph V)
    (hr : ¬ OrdinalRay.HasRay G) {δ : Ordinal} (hδ : ExhaustsAt κ G.neighborSet δ) :
    δ.card ≤ #V := by
  classical
  let r : δ.ToType → Ordinal := fun i => (Ordinal.ToType.toOrd i).1
  have below (i : δ.ToType) : r i < δ :=
    (Ordinal.ToType.toOrd i).2
  let L := layer κ G.neighborSet Set.univ
  have removed (i : δ.ToType) : ∃ v ∈ L (r i), v ∉ L (r i + 1) := by
    obtain ⟨v,hv,hgone⟩ := loses_vertex hi G hr (L (r i)) (hδ.2 _ (below i))
    refine ⟨v,hv,?_⟩
    change v ∉ layer κ G.neighborSet Set.univ (r i+1)
    rwa [successor_layer]
  choose f alive gone using removed
  have sep {i j : δ.ToType} (lt : i < j) : f i ≠ f j := by
    intro eq
    apply gone i
    rw [eq]
    exact antitone_layer κ G.neighborSet Set.univ
      (Order.succ_le_of_lt ((Ordinal.ToType.mk (o := δ)).symm.strictMono lt)) (alive j)
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (sep h eq).elim
    · exact h
    · exact (sep h eq.symm).elim
  simpa only [Cardinal.mk_toType] using Cardinal.mk_le_of_injective inj

theorem exhaustion_bounds {κ μ : Cardinal} (hi : ℵ₀ ≤ κ) (hm : ℵ₀ ≤ μ) (G : SimpleGraph V)
    (nonempty : Nonempty V) (hr : ¬ OrdinalRay.HasRay G) (deg : ∀ x, #(G.neighborSet x) ≤ μ)
    {δ : Ordinal} (hδ : ExhaustsAt κ G.neighborSet δ) :
    0 < δ ∧ δ ≤ (Order.succ μ).ord ∧ δ.card ≤ #V := by
  refine ⟨?_,?_,vertex_bound hi G hr hδ⟩
  · apply lt_of_le_of_ne bot_le
    intro z
    have gone := hδ.1
    change (0 : Ordinal) = δ at z
    rw [← z,zero_layer] at gone
    obtain ⟨v⟩ := nonempty
    have impossible : v ∈ (∅ : Set V) := gone ▸ (Set.mem_univ v)
    exact impossible
  · by_contra! past
    obtain ⟨v,hv⟩ := hδ.2 _ past
    rw [degree_bound_empty hi hm G hr deg] at hv
    exact hv

/-- A word node has one possible parent and one possible child for each
lower ordinal label and branch letter. -/
theorem word_degree {L B : Type} (μ : Cardinal) (hm : ℵ₀ ≤ μ) (hb : #B ≤ μ)
    (r : L → Ordinal) (root : L) (small : ∀ j, #({i : L | r i < r j} : Set L) ≤ μ)
    (v : List (L × B)) : #(wordNeighbors r root v) ≤ μ := by
  let I := {i : L // r i < r (label root v)}
  let extend (a : I × B) := (a.1.val,a.2) :: v
  have cover : wordNeighbors r root v ⊆ Set.range extend ∪ {v.tail} := by
    intro w edge
    obtain forward | back := edge
    · obtain ⟨i,b,e,t⟩ := forward
      exact Or.inl ⟨(⟨i,t⟩,b),e.symm⟩
    · obtain ⟨i,b,e,_⟩ := back
      exact Or.inr (Set.mem_singleton_iff.mpr (congrArg List.tail e).symm)
  have sz : #(I × B) ≤ μ := by
    rw [Cardinal.mk_prod]
    simpa only [I, Cardinal.lift_id] using
      (mul_le_mul (small (label root v)) hb bot_le bot_le).trans_eq (Cardinal.mul_eq_self hm)
  have left : #(Set.range extend) ≤ μ := Cardinal.mk_range_le.trans sz
  have one : (1 : Cardinal) ≤ μ := (Cardinal.one_lt_aleph0.trans_le hm).le
  calc
    _ ≤ #(Set.range extend ∪ {v.tail} : Set (List (L × B))) :=
      Cardinal.mk_le_mk_of_subset cover
    _ ≤ #(Set.range extend) + #({v.tail} : Set (List (L × B))) := Cardinal.mk_union_le _ _
    _ ≤ μ + μ := add_le_add left (by simpa only [Cardinal.mk_singleton] using one)
    _ = μ := by rw [Cardinal.add_eq_max hm,max_self]

theorem ordinal_word_degree {δ : Ordinal} {B : Type} (μ : Cardinal)
    (hm : ℵ₀ ≤ μ) (hb : #B ≤ μ) (cutoff : δ ≤ (Order.succ μ).ord)
    (root : δ.ToType) (v : List (δ.ToType × B)) :
    #(wordNeighbors (Ordinal.typein (· < ·)) root v) ≤ μ := by
  apply word_degree μ hm hb
  intro j
  let rel : δ.ToType → δ.ToType → Prop := (· < ·)
  have eq : ({i : δ.ToType | Ordinal.typein rel i < Ordinal.typein rel j} : Set δ.ToType)
      = {i | i < j} := by
    ext i
    exact Ordinal.typein_lt_typein rel
  rw [eq]
  have pre : Ordinal.typein rel j < (Order.succ μ).ord :=
    ((Ordinal.typein_lt_type rel j).trans_eq (Ordinal.type_toType δ)).trans_le cutoff
  have small : (Ordinal.typein rel j).card ≤ μ := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp pre)
  exact (Ordinal.card_typein (r := rel) j) ▸ small

end DegreePruning
