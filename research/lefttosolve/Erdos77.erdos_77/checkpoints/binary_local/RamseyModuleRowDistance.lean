import RamseyModuleAnchors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77Modules

/-- Outside endpoints at which the two actual adjacency rows disagree. -/
noncomputable def rowDisagreements {X : Type*} [Fintype X]
    (A : SimpleGraph X) (v w : X) : Finset X:=by
  classical
  exact Finset.univ.filter (fun x=>x≠v ∧ x≠w ∧
    ((A.Adj x v ∧ ¬A.Adj x w) ∨ (¬A.Adj x v ∧ A.Adj x w)))

theorem distinguishers_le_row_budget {X : Type*} [Fintype X]
    (A : SimpleGraph X) (M : Finset X) {v : X} (member : v∈M) {D : ℕ}
    (bound : ∀w∈M,w≠v→(rowDisagreements A v w).card≤D) :
    (distinguishers A M).card≤(M.card-1)*D:=by
  classical
  have cover : distinguishers A M⊆(M.erase v).biUnion (rowDisagreements A v):=by
    intro x hx
    have external : x∉M:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    obtain ⟨a,ha,b,hb,red,blue⟩:=(Finset.mem_filter.mp hx).2
    have xv:x≠v:=fun eqn=>external (eqn.symm ▸ member)
    by_cases atv:A.Adj x v
    · have bv:b≠v:=fun eqn=>blue (eqn.symm ▸ atv)
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_erase.mpr ⟨bv,hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,xv,(fun eqn=>external (eqn.symm ▸ hb)),Or.inl ⟨atv,blue⟩⟩⟩
    · have av:a≠v:=fun eqn=>atv (eqn ▸ red)
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_erase.mpr ⟨av,ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,xv,(fun eqn=>external (eqn.symm ▸ ha)),Or.inr ⟨atv,red⟩⟩⟩
  have boundUnion:=Finset.card_biUnion_le_card_mul (M.erase v) (rowDisagreements A v) D
    (fun w hw=>bound w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
  rw [Finset.card_erase_of_mem member] at boundUnion
  exact (Finset.card_le_card cover).trans boundUnion

/-- Through each vertex, at every earlier clique threshold, some other adjacency
row has to realize the associated Hamming separation. Its comparison points omit
both endpoints. This bound applies even to graphs with no nontrivial modules. -/
theorem all_scale_row_obstruction {X : Type*} [Fintype X]
    (A : SimpleGraph X) {n s D : ℕ} (pos : 0<s) (small : s≤n)
    (critical : SimpleGraph.diagonalRamsey (n+1)≤Fintype.card X+1)
    (red : A.CliqueFree (n+1)) (blue : Aᶜ.CliqueFree (n+1)) (v : X)
    (bound : ∀w,w≠v→(rowDisagreements A v w).card≤D) :
    SimpleGraph.diagonalRamsey (s+1)≤2*s+(2*s-2)*D:=by
  obtain ⟨M,vm,size,scale⟩:=every_vertex_all_scales A pos small critical red blue v
  have rows:=distinguishers_le_row_budget A M vm (fun w _ ne=>bound w ne)
  have smaller : M.card-1≤2*s-2:=by omega
  have mult:=Nat.mul_le_mul_right D smaller
  omega

end Erdos77Modules

#print axioms Erdos77Modules.distinguishers_le_row_budget
#print axioms Erdos77Modules.all_scale_row_obstruction
