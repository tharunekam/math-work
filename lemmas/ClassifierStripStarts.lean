import ClassifierStripShape
import ClassifierStripRename

/-! # Normalize the forced seven-rung projection to one of four starts.
Session sess-20261210-0059-a615. -/
namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance
open Cage70.Geometry.GlobalRoot Cage70.MaxRoot Cage70.Strip

def Start (R : Inc) (a b : Bool) : Prop :=
  (∀ i j, Step i j → Adj R (tag a b i) (tag a b j)) ∧
  (∀ i j : Site, i.1.val + 2 = j.1.val →
    (i.2 = 0 ∧ j.2 = 4 ∨ i.2 = 4 ∧ j.2 = 0) → Far R (tag a b i) (tag a b j))

theorem seed_of_projection {R : Inc} {F : Fin 7 → Fin 5 → Node}
    (h : ValidInc 35 R) (perfect : Perfect R)
    (pr : Projection (Adj R) (Far R) F) (root : (F 0 0).1 = false) :
    ∃ (R' : Inc) (a b : Bool), ValidInc 35 R' ∧ Perfect R' ∧ Start R' a b := by
  obtain ⟨a,b,eq⟩ := shape h pr
  obtain ⟨p,hp⟩ := relabel_tags (F := fun i => F i.1 i.2) (projected_color pr root) eq
  have spec (i : Site) : renamedNode p (tag a b i) = F i.1 i.2 := hp i
  refine ⟨renamed R p,a,b,h.perm _ _,renamed_binary p perfect,?_,?_⟩
  · intro i j e
    apply renamed_adj
    rw [spec,spec]
    exact pr.edge _ _ _ _ e
  · intro i j e pos
    apply renamed_far
    rw [spec,spec]
    rcases pos with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
    · exact pr.far _ _ (Or.inl e)
    · exact far_symm (pr.far _ _ (Or.inr e))

theorem maximal_four_forces_five
    (reject : ∀ (T : Inc) (a b : Bool), ValidInc 35 T → Perfect T → Start T a b → False)
    {R : Inc} (h : ValidInc 35 R) (hm : IsMaximal tailEdges R) (four : tailEdges R ≤ 4) :
    ∃ S : Finset V, S.card = 5 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant R i j := by
  by_contra noFive
  obtain ⟨F,pr,root⟩ := seven_of_maximal h hm four noFive
  obtain ⟨T,a,b,hT,perf,start⟩ := seed_of_projection h (perfect_of_maximal h hm four) pr root
  exact reject T a b hT perf start

end Cage70.PerfectStrip
#print axioms Cage70.PerfectStrip.seed_of_projection
#print axioms Cage70.PerfectStrip.maximal_four_forces_five
