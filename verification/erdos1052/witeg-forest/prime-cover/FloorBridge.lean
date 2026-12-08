module
prelude
public import PrimeFloorSound
public import WitegPruneRow5849
@[expose] public section
namespace WitegRow5849
open WitegPrimePoolCover WitegPruneArithmetic

def HasFloors (l : Level) : Prop :=
  ∀ b ∈ l.blocks, ∃ es : List (List Entry),
    checkedFloors WitegPruneRow5849.cfg.w (2^l.exponent) (2^WitegPruneRow5849.cfg.zExp)
      (b.floors.map Prod.fst) es b.floors = true

theorem every_nil {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y := by
  intro y h
  contradiction

theorem every_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hl : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y h
  rcases List.mem_cons.mp h with eq | rest
  · exact eq ▸ hx
  · exact hl y rest
end WitegRow5849
