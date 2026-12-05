import ErdosFirstMomentModular

namespace Erdos77Modular

/-- A bounded-arity modular decomposition of a native finite graph,
with its leaf labels, subset cardinalities and every distinct adjacency
identified with the corresponding data on the original vertices. -/
structure GraphPresentation {V : Type} [Fintype V] (H : SimpleGraph V) (d : ℕ) where
  block : Block
  built : WidthGraph d block
  label : block.V ≃ V
  count : ∀s : block.V→Bool,block.mass s=(Finset.univ.filter (fun v => s (label.symm v)=true)).card
  red : ∀x y,x≠y → (block.edge x y=true ↔ H.Adj (label x) (label y))

namespace GraphPresentation

theorem order_eq_card {V : Type} [Fintype V] {H : SimpleGraph V} {d : ℕ}
    (P : GraphPresentation H d) : order P.block=Fintype.card V := by
  simpa [order] using P.count (fun _ => true)

theorem cap_of_cliqueFree {V : Type} [Fintype V] {H : SimpleGraph V} {d k : ℕ}
    (P : GraphPresentation H d) (c : Bool)
    (free : (if c then H else Hᶜ).CliqueFree k) : Cap P.block c (k-1) := by
  classical
  intro s clique
  let T : Finset V := Finset.univ.filter (fun v => s (P.label.symm v)=true)
  have actual : (if c then H else Hᶜ).IsClique (T : Set V) := by
    intro x hx y hy ne
    have diff : P.label.symm x≠P.label.symm y := fun eq => ne (P.label.symm.injective eq)
    have color:=clique (P.label.symm x) (P.label.symm y) diff
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have red:=P.red _ _ diff
    rw [P.label.apply_symm_apply,P.label.apply_symm_apply] at red
    cases c with
    | false =>
      refine ⟨ne,?_⟩
      intro adj
      have conflict:=red.mpr adj
      rw [color] at conflict
      contradiction
    | true => exact red.mp color
  have small : T.card<k := by
    by_contra! wide
    exact (SimpleGraph.CliqueFree.mono wide free) T ⟨actual,rfl⟩
  rw [P.count]
  change T.card≤k-1
  omega

end GraphPresentation

/-- There exists an actual native Ramsey-critical graph, and every
bounded-width modular decomposition of it satisfies the indicated
exponential-arity constraint. -/
theorem exists_native_critical_width_barrier (k t m : ℕ) (positive : 0<t)
    (scale : 2*t+2≤k) (ceiling : k-1≤2^m) :
    ∃H : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)),
      H.CliqueFree k ∧ Hᶜ.CliqueFree k ∧
      ∀d,GraphPresentation H d → t≤(m+m)*d := by
  have hk : 0<k := by omega
  obtain ⟨H,red,blue⟩:=Erdos77Bounds.exists_critical_graph hk
  refine ⟨H,red,blue,?_⟩
  intro d P
  apply critical_width_exponent P.built (P.cap_of_cliqueFree true red)
    (P.cap_of_cliqueFree false blue) _ positive scale ceiling
  rw [P.order_eq_card,Fintype.card_fin]
  have hR:=Erdos77Bounds.le_diagonalRamsey k
  omega

end Erdos77Modular

#print axioms Erdos77Modular.GraphPresentation.order_eq_card
#print axioms Erdos77Modular.GraphPresentation.cap_of_cliqueFree
#print axioms Erdos77Modular.exists_native_critical_width_barrier
