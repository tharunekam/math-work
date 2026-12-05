import PatternJoin
import Compose
import CubeBlocks

namespace EricksonFamily

inductive Realized : Nat → Nat → Prop where
  | ofPattern {V C : Type} [Fintype V] [Fintype C] (p : Pattern V C) :
    Realized (Fintype.card V) (Fintype.card C)

private theorem realized_fin {n k : Nat} (h : Nonempty (Pattern (Fin n) (Fin k))) :
    Realized n k := by
  obtain ⟨p⟩ := h
  simpa only [Fintype.card_fin] using Realized.ofPattern p

private theorem realized_join {n k m l : Nat} (a : Realized n k) (b : Realized m l) :
    Realized (n+m) (k+l+n*m) := by
  cases a with
  | ofPattern a =>
    cases b with
    | ofPattern b =>
      simpa only [Fintype.card_sum,Fintype.card_prod,Nat.add_assoc] using
        Realized.ofPattern (join a b)

private def trivialPattern (n : Nat) (small : n≤1) : Pattern (Fin n) (Fin 0) where
  edge := fun _ _ => none
  symm := fun _ _ => rfl
  colored := by
    intro i j diff
    exact (diff (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
  palette := fun _ => ∅
  mem := by intro S z; exact Fin.elim0 z
  full := by ext z; exact Fin.elim0 z
  spec := by
    intro S
    have b := Finset.card_le_univ S
    simp only [Fintype.card_fin] at b
    have hs : S.card=0 ∨ S.card=1 := by omega
    rcases hs with h | h
    · rw [h]; exact spec_rainbow 0
    · rw [h]; exact spec_rainbow 1

theorem realize_spec {n k : Nat} (h : Spec n k) : Realized n k := by
  exact compose_spec (realized_fin ⟨trivialPattern 0 (by decide)⟩)
    (realized_fin ⟨trivialPattern 1 (by decide)⟩) realized_join
    (realized_fin EricksonXor.prefix4) (realized_fin EricksonXor.prefix6)
    (realized_fin EricksonXor.prefix7) (realized_fin EricksonXor.prefix8) h

end EricksonFamily
