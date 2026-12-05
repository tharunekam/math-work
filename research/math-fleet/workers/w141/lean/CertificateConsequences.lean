import QuotientCheck
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Consequences of the singleton-root certificate for nonempty graphs,
arbitrary graph embeddings, and individual connected components. -/

namespace W141

open SimpleGraph
open scoped BigOperators

section

variable (db : ℕ → QuotientRow) (total root : ℕ) (within : root < total)
  (unitOrder : (db root).order = 1) (empty : (db root).edges = [])
  (checked : ∀ i : Fin total, quotientOK db i = true)

include within unitOrder empty checked

theorem quartic_order_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4)
    (noSquare : ¬cycleGraph 4 ⊑ G) (noEight : ¬cycleGraph 8 ⊑ G) :
    21 ≤ Fintype.card V := by
  by_contra lower
  let v : V := Classical.choice inferInstance
  have initial : Realizes G [v] v (db root).order (db root).edges := by
    rw [unitOrder, empty]
    exact ⟨rfl, by simp, by simp⟩
  exact quotient_sound G regular (by omega) noSquare noEight db total checked
    v root within [v] initial

theorem quartic_copy_order_lower_bound {V W : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (regular : ∀ v, G.degree v = 4) (copy : G ⊑ H)
    (noSquare : ¬cycleGraph 4 ⊑ H) (noEight : ¬cycleGraph 8 ⊑ H) :
    21 ≤ Fintype.card V :=
  quartic_order_lower_bound db total root within unitOrder empty checked G regular
    (fun square => noSquare (square.trans copy)) (fun eight => noEight (eight.trans copy))

theorem quartic_component_order_lower_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4)
    (noSquare : ¬cycleGraph 4 ⊑ G) (noEight : ¬cycleGraph 8 ⊑ G)
    (C : G.ConnectedComponent) : 21 ≤ Nat.card C.supp := by
  classical
  rw [Nat.card_eq_fintype_card]
  letI : Nonempty C.supp := C.nonempty_supp.to_subtype
  let K := G.induce C.supp
  have localRegular (x : C.supp) : K.degree x = 4 := by
    have same : K.degree x = G.degree x.val :=
      degree_induce_of_neighborSet_subset fun _ h => C.mem_supp_of_adj_mem_supp x.property h
    exact same.trans (regular x.val)
  exact quartic_copy_order_lower_bound db total root within unitOrder empty checked K G localRegular
    ⟨SimpleGraph.Copy.induce G C.supp⟩ noSquare noEight

theorem quartic_component_count_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4)
    (noSquare : ¬cycleGraph 4 ⊑ G) (noEight : ¬cycleGraph 8 ⊑ G) :
    21 * Nat.card G.ConnectedComponent ≤ Fintype.card V := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let q := G.connectedComponentMk
  have size (C : G.ConnectedComponent) : 21 ≤ Fintype.card {v : V // q v = C} := by
    have lower := quartic_component_order_lower_bound db total root within unitOrder empty checked
      G regular noSquare noEight C
    change 21 ≤ Nat.card {v : V // q v = C} at lower
    rwa [Nat.card_eq_fintype_card] at lower
  calc
    21 * Fintype.card G.ConnectedComponent = ∑ _ : G.ConnectedComponent, 21 := by simp [Nat.mul_comm]
    _ ≤ ∑ C : G.ConnectedComponent, Fintype.card {v : V // q v = C} :=
      Finset.sum_le_sum fun C _ => size C
    _ = Fintype.card V := by
      symm
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv q), Fintype.card_sigma]

end

end W141
