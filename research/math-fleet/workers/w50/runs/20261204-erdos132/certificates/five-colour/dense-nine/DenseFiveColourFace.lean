import DenseSixPhysical
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

namespace Erdos132.DenseFiveColourFace
open Erdos132.DenseProjection Erdos132.DenseSixPhysical Erdos132.PatternRestriction

private theorem occurs (d : Colouring 6 5) (i j : Fin 6) (h : i<j) :
    label d i j ∈ digits d := by
  fin_cases i <;> fin_cases j <;> first | omega | simp [digits]

private theorem occurs_ne (d : Colouring 6 5) (i j : Fin 6) (h : i≠j) :
    label d i j ∈ digits d := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact occurs d i j lt
  · have eq : label d i j=label d j i := by unfold label; rw [min_comm i j,max_comm i j]
    rw [eq]
    exact occurs d j i gt

/-- A six-site face of a five-colour realization with at most four labels
has the same normalized code as a genuine four-colour realization. Padding
the observed palette retains the injectivity required by Realizable even
when some of its four formal labels do not occur. -/
theorem reduce_palette (d : Colouring 6 5) (physical : Realizable d)
    (few : (digits d).toFinset.card≤4) :
    ∃ c : Colouring 6 4, Realizable c ∧ encoded (digits d)=encoded (digits c) := by
  classical
  obtain ⟨T,sub,_,size⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (digits d).toFinset) few (by decide : 4≤(Finset.univ : Finset (Fin 5)).card)
  let equiv : T ≃ Fin 4 := Finset.equivFinOfCardEq size
  let back : Fin 4 ↪ Fin 5 := equiv.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let project (v : Fin 5) : Fin 4 := if h : v∈T then equiv ⟨v,h⟩ else 0
  have retract (v : Fin 5) (used : v∈digits d) : back (project v)=v := by
    have mem : v∈T := sub (List.mem_toFinset.mpr used)
    change (equiv.symm (if h : v∈T then equiv ⟨v,h⟩ else 0)).val=v
    rw [dif_pos mem,Equiv.symm_apply_apply]
  let c : Colouring 6 4 := fun i j => project (d i j)
  have lift (i j : Fin 6) (h : i≠j) : label d i j=back (label c i j) :=
    (retract _ (occurs_ne d i j h)).symm
  let e : Embedding c d := ⟨Function.Embedding.refl _,back,lift⟩
  refine ⟨c,restrict_realization e physical,?_⟩
  have eq : digits d = (digits c).map back := by
    unfold digits
    simp only [List.map_cons,List.map_nil]
    rw [lift 0 1 (by decide),lift 0 2 (by decide),lift 0 3 (by decide),lift 0 4 (by decide),lift 0 5 (by decide),lift 1 2 (by decide),lift 1 3 (by decide),lift 1 4 (by decide),lift 1 5 (by decide),lift 2 3 (by decide),lift 2 4 (by decide),lift 2 5 (by decide),lift 3 4 (by decide),lift 3 5 (by decide),lift 4 5 (by decide)]
  rw [eq,encoded_map _ (fun h => back.injective h)]

theorem recognizes_of_roots (audited : AllRootsChecked) (d : Colouring 6 5)
    (physical : Realizable d) (few : (digits d).toFinset.card≤4) :
    AllSix.recognizes (encoded (digits d))=true := by
  obtain ⟨c,h,e⟩ := reduce_palette d physical few
  rw [e]
  exact DenseSixPhysical.recognizes_of_roots audited c h

theorem impossible_of_roots (audited : AllRootsChecked) (d : Colouring 6 5)
    (few : (digits d).toFinset.card≤4) (rejected : AllSix.recognizes (encoded (digits d))=false) :
    ¬Realizable d := by
  intro physical
  have yes := recognizes_of_roots audited d physical few
  simp [rejected] at yes

end Erdos132.DenseFiveColourFace
#print axioms Erdos132.DenseFiveColourFace.reduce_palette
#print axioms Erdos132.DenseFiveColourFace.impossible_of_roots
