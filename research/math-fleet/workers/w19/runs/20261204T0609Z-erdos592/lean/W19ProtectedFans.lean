/- SPDX-License-Identifier: Apache-2.0 -/
import W19CliqueSubdivision

/-! A genuine one-vertex extension for an induced clique subdivision.
Every finite past is protected. New midpoints have exactly one specified
old neighbor each and cannot have edges to one another. -/
namespace W19ProtectedFans
open Ordinal Set W19OmegaRows W19CodegreeFans
noncomputable section

structure Base (g : SimpleGraph Carrier) where
  space : Set Carrier
  centers : Set Carrier
  inside : centers ⊆ space
  full : typeLT centers = target
  bound : ∀ v, ∃ c : Carrier, ∀ p ∈ space, c < p → ¬g.Adj v p
  fan : ∀ v ∈ centers, ∀ k : ℕ, ∃ z ∈ centers,
    ∀ y ∈ centers, z < y → Nonempty (Fin k ↪ Common g space v y)

theorem from_countergraph (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (noFull : ∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target)
    (S : Set Carrier) (hS : typeLT S = target) :
    ∃ q : Base g, q.space ⊆ S := by
  have : Countable Carrier := inferInstanceAs (Countable (Σ n : ℕ, Nest ℕ n))
  have : Nonempty Carrier := ⟨row 0 0⟩
  have : NoMaxOrder Carrier := by
    apply isSuccPrelimit_type_lt_iff.mp
    rw [carrier_type]
    exact (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit
  obtain ⟨R,hRS,hR,cap⟩ := W19NeighborhoodPruning.locally_bounded_full_copy
    carrier_type g tri noFull S hS
  obtain ⟨U,hUR,hU,fan⟩ := W19EventualFans.simultaneous g tri R hR (fun I _ => noFull I)
  refine ⟨⟨R,U,hUR,hU,?_,?_⟩,hRS⟩
  · intro v
    obtain ⟨c,_,h⟩ := cap v
    exact ⟨c,h⟩
  · intro v hv k
    obtain ⟨z,hz,h⟩ := fan v hv k
    exact ⟨z,hz,fun y hy hzy => (h y hy hzy).2⟩

abbrev FiniteCodegrees (g : SimpleGraph Carrier) :=
  ∀ v w : Carrier, v ≠ w → (g.commonNeighbors v w).Finite

private theorem above {U : Set Carrier} (hU : typeLT U = target) (c : Carrier) :
    ∃ y ∈ U, c < y := by
  by_contra! no
  have : NoMaxOrder Carrier := by
    apply isSuccPrelimit_type_lt_iff.mp
    rw [carrier_type]
    exact (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit
  let f (x : U) : Set.Iic c := ⟨x.val,no x.val x.property⟩
  have lt := (W19NeighborhoodPruning.monoBound f (fun _ _ h => h)).trans_lt
    (W19NeighborhoodPruning.bounded_prefix_small c)
  rw [hU,carrier_type] at lt
  exact lt_irrefl _ lt

private theorem fresh_of_large {V : Type*} (A : Set V) (F : Finset V)
    (large : Nonempty (Fin (F.card+1) ↪ A)) : ∃ x ∈ A, x ∉ F := by
  obtain ⟨f⟩ := large
  by_contra! none
  let hit (t : Fin (F.card+1)) : F := ⟨(f t).val,none _ (f t).property⟩
  have inj : Function.Injective hit := fun _ _ eq =>
    f.injective (Subtype.ext (congrArg (fun x : F => x.val) eq))
  have clash := Fintype.card_le_of_injective hit inj
  simp at clash

/-- Extend at a new center, simultaneously installing a fresh midpoint
for each chosen old branch. F can include every previously installed
branch and midpoint. -/
theorem extend (g : SimpleGraph Carrier) (tri : g.CliqueFree 3) (finite : FiniteCodegrees g)
    (q : Base g) (F : Finset Carrier) (J : Finset q.centers)
    (recorded : ∀ j ∈ J, (j : Carrier) ∈ F) :
    ∃ y ∈ q.centers, (∀ p ∈ F, p < y ∧ ¬g.Adj p y) ∧
      ∃ m : J ↪ Carrier, (∀ i : J, m i ∈ q.space ∧ m i ∉ F ∧ g.Adj (i.val : Carrier) (m i) ∧
        g.Adj (m i) y ∧ ∀ p ∈ F, p ≠ (i.val : Carrier) → ¬g.Adj p (m i)) ∧
        ∀ i j : J, ¬g.Adj (m i) (m j) := by
  classical
  let common (v p : Carrier) : Finset Carrier :=
    if h : v = p then ∅ else (finite v p h).toFinset
  let bad (v : Carrier) := F ∪ F.biUnion (common v)
  have forbid {v p x : Carrier} (hp : p ∈ F) (ne : p ≠ v)
      (vx : g.Adj v x) (px : g.Adj p x) : x ∈ bad v := by
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨p,hp,by simpa [common,Ne.symm ne] using g.mem_commonNeighbors.mpr ⟨vx,px⟩⟩
  choose top stop using q.bound
  have reach (i : J) := q.fan i.val.val i.val.property ((bad i.val.val).card+1)
  choose z hz after using reach
  let caps := F ∪ F.image top ∪ Finset.univ.image z
  have : Nonempty Carrier := ⟨row 0 0⟩
  obtain ⟨c,hc⟩ := caps.finite_toSet.bddAbove
  obtain ⟨y,hy,hcy⟩ := above q.full c
  have later {a : Carrier} (ha : a ∈ caps) : a < y := (hc ha).trans_lt hcy
  have boundF (p : Carrier) (hp : p ∈ F) : p < y ∧ ¬g.Adj p y := by
    refine ⟨later (Finset.mem_union_left _ (Finset.mem_union_left _ hp)),stop p y (q.inside hy) ?_⟩
    exact later (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem top hp)))
  have pick (i : J) : ∃ x ∈ Common g q.space i.val.val y, x ∉ bad i.val.val :=
    fresh_of_large _ _ (after i y hy (later (Finset.mem_union_right _
      (Finset.mem_image_of_mem z (Finset.mem_univ i)))))
  choose m hm clear using pick
  have noEdge (i : J) (p : Carrier) (hp : p ∈ F) (hne : p ≠ i.val.val) :
      ¬g.Adj p (m i) := fun px => clear i (forbid hp hne (hm i).2.1 px)
  have inj : Function.Injective m := by
    intro i j eq
    by_contra ne
    have neq : j.val.val ≠ i.val.val := fun same => ne (Subtype.ext (Subtype.ext same.symm))
    apply noEdge i j.val.val (recorded _ j.property) neq
    rw [eq]
    exact (hm j).2.1
  refine ⟨y,hy,boundF,⟨m,inj⟩,?_,?_⟩
  · intro i
    exact ⟨(hm i).1,fun inF => clear i (Finset.mem_union_left _ inF),
      (hm i).2.1,(hm i).2.2,noEdge i⟩
  · intro i j adj
    exact g.isIndepSet_neighborSet_of_triangleFree tri y (hm i).2.2.symm
      (hm j).2.2.symm adj.ne adj
end
end W19ProtectedFans
