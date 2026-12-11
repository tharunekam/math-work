import DependentRowInteractions
import FinitePortComponents

/-! # Universal row-interaction graphs at finite width -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- For finite nonempty rows, one vertex at level k suffices in every row of
size at least k+1. At level k all edges meet a row of size exactly k+1. -/
def finiteWidthGraph {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    SimpleGraph (Σ i, Fin (a i + 1)) where
  Adj z w := z.2.val = w.2.val ∧ (a z.1 = z.2.val ∨ a w.1 = w.2.val) ∧ H.Adj z.1 w.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem finite_width_graph_realizes {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    dependentRowInteraction (finiteWidthGraph a H) = H := by
  ext i j
  constructor
  · rintro ⟨_,x,y,h⟩
    exact h.2.2
  · intro h
    let k := min (a i) (a j)
    let x : Fin (a i + 1) := ⟨k,Nat.lt_succ_of_le (min_le_left _ _)⟩
    let y : Fin (a j + 1) := ⟨k,Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine ⟨h.ne,x,y,rfl,?_,h⟩
    rcases le_total (a i) (a j) with le | le
    · exact Or.inl (min_eq_left le).symm
    · exact Or.inr (min_eq_right le).symm

theorem finite_width_graph_rayless {I : Type} (a : I → ℕ) (few : ∀ k, {i | a i = k}.Finite)
    (H : SimpleGraph I) : ¬ HasRay (finiteWidthGraph a H) := by
  classical
  rintro ⟨p, inj, step⟩
  let k := (p 0).2.val
  have level (n : ℕ) : (p n).2.val = k := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).1.symm.trans ih
  have pick (n : ℕ) : ∃ d : Fin 2, a (p (2*n+d.val)).1 = k := by
    rcases (step (2*n)).2.1 with h | h
    · exact ⟨0,by simpa using h.trans (level (2*n))⟩
    · exact ⟨1,h.trans (level (2*n+1))⟩
  choose d good using pick
  let t (n : ℕ) := 2*n+(d n).val
  let c (n : ℕ) : {i | a i = k} := ⟨(p (t n)).1,good n⟩
  let center (i : I) : Σ j, Fin (a j + 1) := ⟨i,Fin.last (a i)⟩
  have center_eq (z : Σ j, Fin (a j + 1)) (h : z.2.val = a z.1) : z = center z.1 := by
    rcases z with ⟨i,v⟩
    exact congrArg (Sigma.mk i) (Fin.ext h)
  have id (n : ℕ) : p (t n) = center (c n).val :=
    center_eq _ ((level (t n)).trans (good n).symm)
  have distinct : Function.Injective c := by
    intro n m h
    have eq := inj ((id n).trans ((congrArg (fun z : {i | a i = k} => center z.val) h).trans (id m).symm))
    have nlt := (d n).isLt
    have mlt := (d m).isLt
    dsimp only [t] at eq
    omega
  have large : ℵ₀ ≤ #({i | a i = k} : Set I) := by
    simpa using Cardinal.mk_le_of_injective distinct
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr (few k)).not_ge large

/-- A clique of uniformly finite rows in a rayless graph has finitely many rows. -/
theorem finite_width_clique_class {I : Type} (a : I → ℕ) (G : SimpleGraph (Σ i, Fin (a i + 1)))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) (k : ℕ) :
    {i | a i = k}.Finite := by
  classical
  by_contra bad
  let B := {i : I | a i = k}
  have : Infinite B := Set.infinite_coe_iff.mpr bad
  let r := Infinite.natEmbedding B
  let e (n : ℕ) : Fin (k+1) ≃ Fin (a (r n).val + 1) := finCongr (by rw [(r n).property])
  let f (z : ℕ ×ₗ Fin (k+1)) : Σ i, Fin (a i + 1) :=
    ⟨(r (ofLex z).1).val,e (ofLex z).1 (ofLex z).2⟩
  have inj : Function.Injective f := by
    rintro ⟨n,x⟩ ⟨m,y⟩ eq
    have nm : n = m := r.injective (Subtype.ext (congrArg Sigma.fst eq))
    subst m
    have xy : x = y := (e n).injective (eq_of_heq (Sigma.mk.inj eq).2)
    cases xy
    rfl
  let K := G.comap f
  have clique (n m : ℕ) (lt : n < m) : (rowInteraction K).Adj n m := by
    have ne : (r n).val ≠ (r m).val := fun h => lt.ne (r.injective (Subtype.ext h))
    have hit : (dependentRowInteraction G).Adj (r n).val (r m).val := by rw [complete]; exact ne
    obtain ⟨x,y,edge⟩ := hit.2
    refine ⟨lt.ne,(e n).symm x,(e m).symm y,?_⟩
    change G.Adj ⟨(r n).val,(e n) ((e n).symm x)⟩ ⟨(r m).val,(e m) ((e m).symm y)⟩
    simpa only [Equiv.apply_symm_apply] using edge
  have classes (n : ℕ) : PortClasses K n k := by
    refine ⟨id,?_⟩
    intro x y _ _ h
    exact (show x = y from h) ▸ SimpleGraph.Reachable.refl _
  obtain ⟨p, distinct, edges⟩ := hasRay_of_finitely_many_port_classes K id Function.injective_id clique k classes
  exact rayless ⟨f ∘ p,inj.comp distinct,edges⟩

/-- All graphs are realizable with these finite, nonempty prescribed rows
exactly when every individual finite row size occurs only finitely often. -/
theorem all_finite_row_graphs_iff {I : Type} (a : I → ℕ) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Σ i, Fin (a i + 1)),
      ¬ HasRay G ∧ dependentRowInteraction G = H) ↔ ∀ k, {i | a i = k}.Finite := by
  constructor
  · intro all
    obtain ⟨G,rayless,complete⟩ := all ⊤
    exact finite_width_clique_class a G rayless complete
  · intro few H
    exact ⟨finiteWidthGraph a H,finite_width_graph_rayless a few H,finite_width_graph_realizes a H⟩

end OrdinalRay

#print axioms OrdinalRay.finiteWidthGraph
#print axioms OrdinalRay.finite_width_graph_realizes
#print axioms OrdinalRay.finite_width_graph_rayless
#print axioms OrdinalRay.finite_width_clique_class
#print axioms OrdinalRay.all_finite_row_graphs_iff
