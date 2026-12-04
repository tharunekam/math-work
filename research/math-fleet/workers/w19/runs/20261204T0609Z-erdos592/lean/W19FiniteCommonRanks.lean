/- SPDX-License-Identifier: Apache-2.0 -/
import W19FiniteGuardGrid
import Mathlib.Data.Fin.Tuple.Embedding

/-! In every graph lacking a full independent copy of ω^(ω^ω), every fixed
finite number of distinct vertices can have internal joint-neighborhood
order types arbitrarily close to the target, inside any full suborder. -/
namespace W19FiniteCommonRanks
open Ordinal Set W19OmegaRows W19BlockResidual W19FiniteGuardGrid

private theorem transfer (k : ℕ) (core : ∀ g : SimpleGraph Carrier,
    (∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target) →
    ∀ a < target, Rich g univ k a) : Law k := by
  intro V _ _ g S room no a ha
  obtain ⟨f⟩ := type_le_iff'.mp (carrier_type.le.trans room)
  let into : Carrier ↪o S := OrderEmbedding.ofStrictMono f (fun _ _ h => f.map_rel_iff.mpr h)
  let e : Carrier ↪o V := into.trans (OrderEmbedding.subtype (· ∈ S))
  let graph := g.comap e
  have noPull (J : Set Carrier) (ind : graph.IsIndepSet J) : typeLT J ≠ target := by
    obtain ⟨hi,ht⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g ind
    intro eq
    apply no (e '' J) _ hi (ht.trans eq)
    rintro _ ⟨x,_,rfl⟩
    exact (into x).property
  obtain ⟨c,_,large⟩ := core graph noPull a ha
  let d := c.trans e.toEmbedding
  let embed (v : common graph univ c) : common g S d := ⟨e v.val,(into v.val).property,
    fun t => v.property.2 t⟩
  exact ⟨d,fun t => (into (c t)).property,
    large.trans_le (W19NeighborhoodPruning.monoBound embed (fun _ _ h => e.strictMono h))⟩

private theorem zero : Law 0 := by
  intro V _ _ g S room _ a ha
  let c : Fin 0 ↪ V := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  let emb (v : S) : common g S c := ⟨v.val,v.property,fun t => t.elim0⟩
  exact ⟨c,fun t => t.elim0,ha.trans_le (room.trans (W19NeighborhoodPruning.monoBound emb
    (fun _ _ h => h)))⟩

private theorem extend_rank (k : ℕ) (previous : Law k) : Law (k+1) := by
  classical
  apply transfer
  intro g no a ha
  by_contra stop
  have bound (c : Fin (k+1) ↪ Carrier) : typeLT (common g univ c) ≤ a :=
    le_of_not_gt (fun high => stop ⟨c,fun _ => mem_univ _,high⟩)
  have hω : (ω : Ordinal.{0}) < target := by
    have eq : rank 0 = ω := by simp [rank]
    exact eq ▸ rank_lt_target 0
  obtain ⟨m,hm⟩ : ∃ m : ℕ, max a (ω : Ordinal.{0}) < rank m := by
    by_contra! small
    exact (not_le_of_gt (max_lt ha hω)) (cofinal _ small)
  obtain ⟨q⟩ := W19FiniteGuardGrid.build k m previous ((le_max_right _ _).trans_lt hm) g no
  let X := (rank m).ToType
  have hX : typeLT X = rank m := type_toType _
  have someX : Nonempty X := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hX]; exact opow_ne_zero _ omega0_ne_zero)
  have : Countable Carrier := inferInstanceAs (Countable (Σ n : ℕ, Nest ℕ n))
  let := Encodable.ofCountable Carrier
  let index (n : ℕ) := (Encodable.decode (α := Carrier) n).getD (row 0 0)
  have dec (v : Carrier) : index (Encodable.encode v) = v := by simp [index]
  let guard (i j : Carrier) (x : X) := Fin.Embedding.cons (q.center (height i))
    (a := q.point j x) (fun ⟨t,eq⟩ => q.off j x (height i) t eq.symm)
  have next (n : ℕ) (old : ∀ j : ℕ, j<n → X) : ∃ x : X, ∀ j (h : j<n),
      ¬g.Adj (q.point (index j) (old j h)) (q.point (index n) x) := by
    let avoid (j : Fin n) := common g univ (guard (index n) (index j.val) (old j.val j.isLt))
    obtain ⟨f,_,miss⟩ := W19UniformRanks.avoidFinite (q.point (index n)) (q.strict _) hX avoid
      (fun j => (bound _).trans_lt ((le_max_left _ _).trans_lt hm)) Finset.univ
    let x := f (Classical.choice someX)
    refine ⟨x,fun j h adj => ?_⟩
    apply miss _ ⟨j,h⟩ (Finset.mem_univ _)
    exact ⟨mem_univ _,fun t => Fin.cases adj (fun t => q.linked (index n) x t) t⟩
  choose pick works using next
  let chosen : ℕ → X := Nat.lt_wfRel.wf.fix pick
  have cut {i j : ℕ} (h : i<j) :
      ¬g.Adj (q.point (index i) (chosen i)) (q.point (index j) (chosen j)) := by
    have eq : chosen j = pick j (fun i _ => chosen i) := WellFounded.fix_eq _ _ j
    rw [eq]
    exact works j (fun t _ => chosen t) i h
  have all (i j : ℕ) : ¬g.Adj (q.point (index i) (chosen i)) (q.point (index j) (chosen j)) := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact cut h
    · exact g.loopless.irrefl _
    · exact fun adj => cut h adj.symm
  let pt (i : Carrier) := q.point i (chosen (Encodable.encode i))
  let I := range pt
  apply no I _ (le_antisymm ((type_set_le I).trans_eq carrier_type) (cofinal _ ?_))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    simpa only [pt,dec] using all (Encodable.encode i) (Encodable.encode j)
  · intro n
    let insert (v : Nest ℕ n) : I := ⟨pt (row n v),mem_range_self _⟩
    exact (level_type n).ge.trans (W19NeighborhoodPruning.monoBound insert
      (fun _ _ h => q.ordered n _ _ h _ _))

/-- Every finite arity, every proper ordinal threshold and every full
suborder. The same graph and order carry all witnesses. -/
theorem cofinal_common (k : ℕ) : Law k := by
  induction k with
  | zero => exact zero
  | succ k ih => exact extend_rank k ih
end W19FiniteCommonRanks
