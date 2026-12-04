/- SPDX-License-Identifier: Apache-2.0
Finite patterns that occur in every full suborder can be assembled into one
induced sequence with ordered, mutually anticomplete blocks above prescribed floors.
-/
import W19PentagonBooks
namespace W19OrderedFinitePatterns
open Ordinal Set
universe u
noncomputable section
variable {V : Type u} [LinearOrder V] [WellFoundedLT V] {γ : Ordinal.{u}}

private theorem above (hV : typeLT V=ω^(ω^γ)) {U : Set V} (hu : typeLT U=typeLT V) (xs : List V) :
    ∃ T⊆U,typeLT T=typeLT V ∧ ∀ y∈T,∀ x∈xs,x<y := by
  let : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  induction xs with
  | nil => exact ⟨U,Subset.rfl,hu,by simp⟩
  | cons x xs ih =>
    obtain ⟨T,sub,full,larger⟩ := ih
    refine ⟨T \ Iic x,fun _ h => sub h.1,
      (W19NeighborhoodPruning.delete_small hV _ (full.trans hV) _
        ((W19NeighborhoodPruning.bounded_prefix_small x).trans_eq hV)).trans hV.symm,?_⟩
    intro y hy z hz
    rcases List.mem_cons.mp hz with rfl|old
    · exact lt_of_not_ge hy.2
    · exact larger y hy.1 z old

theorem assemble (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V)
    (size : ℕ→ℕ) (P : (n : ℕ)→SimpleGraph (Fin (size n))) (floor : ℕ→V)
    (recurs : ∀ n U,U⊆S → typeLT U=typeLT V → ∃ e : P n ↪g G,Set.range e⊆U) :
    ∃ e : (n : ℕ)→P n ↪g G,
      (∀ n,Set.range (e n)⊆S ∧ ∀ j,floor n<e n j) ∧
      ∀ i j,i<j → ∀ x y,e i x<e j y ∧ ¬G.Adj (e i x) (e j y) := by
  classical
  let E (n : ℕ) := {e : P n ↪g G // Set.range e⊆S ∧ ∀ j,floor n<e j}
  have next (n : ℕ) (past : ∀ i : ℕ,i<n → E i) :
      ∃ e : E n,∀ i (hi : i<n),∀ x y,(past i hi).val x<e.val y ∧ ¬G.Adj ((past i hi).val x) (e.val y) := by
    let bad := (List.finRange n).flatMap fun i =>
      (List.finRange (size i.val)).map fun x => (past i.val i.isLt).val x
    obtain ⟨U,us,hu,clear⟩ := W19PentagonBooks.fresh hV G free (Subset.rfl : S⊆S) full no bad
    obtain ⟨T,tu,ht,larger⟩ := above hV hu (floor n::bad)
    obtain ⟨e,et⟩ := recurs n T (tu.trans us) ht
    have mem (y) : e y∈T := et ⟨y,rfl⟩
    refine ⟨⟨e,et.trans (tu.trans us),fun y => larger _ (mem y) _ List.mem_cons_self⟩,?_⟩
    intro i hi x y
    have old : (past i hi).val x∈bad := List.mem_flatMap.mpr
      ⟨⟨i,hi⟩,List.mem_finRange _,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩
    exact ⟨larger _ (mem y) _ (List.mem_cons_of_mem _ old),(clear _ (tu (mem y)) _ old).2⟩
  choose pick safe using next
  let series : (n : ℕ)→E n := Nat.lt_wfRel.wf.fix pick
  refine ⟨fun n => (series n).val,fun n => (series n).property,?_⟩
  intro i j ij
  have eq : series j=pick j (fun k _ => series k) := WellFounded.fix_eq _ _ j
  change ∀ x y,(series i).val x<(series j).val y ∧ ¬G.Adj ((series i).val x) ((series j).val y)
  rw [eq]
  exact safe j (fun k _ => series k) i ij

theorem pentagons [Countable V] [Nonempty V] (nz : γ≠0) (hV : typeLT V=ω^(ω^γ))
    (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V)
    (floor : ℕ→V) :
    ∃ e : ℕ→(SimpleGraph.cycleGraph 5) ↪g G,
      (∀ n,Set.range (e n)⊆S ∧ ∀ j,floor n<e n j) ∧
      ∀ i j,i<j → ∀ x y,e i x<e j y ∧ ¬G.Adj (e i x) (e j y) := by
  apply assemble hV G free S full no (fun _ => 5) (fun _ => SimpleGraph.cycleGraph 5) floor
  intro n U us hu
  by_contra none
  obtain ⟨I,iu,ind,eq⟩ := W19PrincipalPentagons.independent nz hV G free U hu none
  exact no I (iu.trans us) ind eq

end
end W19OrderedFinitePatterns
