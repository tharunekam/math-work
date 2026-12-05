import PackedRing

namespace W402.Ring5Arc2

open SimpleGraph

private def bank0 : Array String := #[
  "CfTaNUgAgVjEjo",
  "Fz6bIbAiVhgiH",
  "Lm2qiVhiim",
  "LQWViBhl"]

private def entry (i : ℕ) : SearchRow × List RingWitness :=
  let k := i / 32
  let text := bank0[i%32]?.getD ""
  decodeRingCell 8 i text

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : RingWitness := (entry i).2[j]?.getD .none
private def guard (i j k : ℕ) (E : EdgeList) : Bool := ringOK 5 k E (witness i j)

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block0 : ∀ j : Fin 4, guardedRowValid db guard 8 (0+j.val) = true :=
  by decide +kernel

private theorem allRows (i : Fin 4) : guardedRowValid db guard 8 i = true := by
  simpa using block0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (cap : Fintype.card V ≤ 8) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) (apart : ¬ G.Adj a b)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (maximal : ∀ m j, RingSeed G a b m j → m ≤ 5)
    (seed : RingSeed G a b 5 2) : Dyadic G :=
  ring_search_conclude (total := 4) (root := 3) G cap floor ordinary apart atA atB
    maximal seed.placed db witness [0,1,2,3,4] (by decide) (by decide +kernel) allRows

end W402.Ring5Arc2
