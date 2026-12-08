prelude
import PureLegalPermutation
import CharacterPairing

namespace Rule30Control

open Rule30Idle (Bits)
open Rule30BinaryTower (FiniteMap Character char_one)
local infixl:65 " ⊻ " => Bool.xor

private theorem singletonValid {w : Nat} {g : Gate} (h : Gate.valid w g) :
    All (Gate.valid w) [g] := by
  intro t ht
  cases ht with
  | head => exact h
  | tail _ h => cases h

private noncomputable def pureGateChar (w : Nat) (f : FiniteMap (Bits w) → Bool) (g : Gate) : Bool :=
  @dite Bool (Gate.valid w g) (Classical.propDecidable _)
    (fun h => f (wordPerm w [g] (singletonValid h))) (fun _ => false)

private theorem read_character_on_word (w : Nat) (f : FiniteMap (Bits w) → Bool)
    (hf : Character (legalPerm w) f) : ∀ gs (h : All (Gate.valid w) gs),
    signature (pureGateChar w f) gs=f (wordPerm w gs h)
  | [],h => by
    have unit : wordPerm w [] h=1 := FiniteMap.ext_map fun x =>
      (wordPerm_apply w [] h x).trans (pack_unpack w x)
    rw [unit,char_one (legalPerm_closed w) hf]
    rfl
  | g::gs,h => by
    have hg : Gate.valid w g := h g (.head _)
    have hl : All (Gate.valid w) gs := fun v hv => h v (.tail _ hv)
    have combined : wordPerm w (g::gs) h=wordPerm w [g] (singletonValid hg)*wordPerm w gs hl :=
      wordPerm_append w [g] gs (singletonValid hg) hl h
    change pureGateChar w f g ⊻ signature (pureGateChar w f) gs=_
    rw [read_character_on_word w f hf gs hl,combined,
      hf _ _ (wordPerm_legal w [g] _) (wordPerm_legal w gs hl)]
    simp [pureGateChar,hg]

theorem pure_gate_character (w : Nat) (f : FiniteMap (Bits w) → Bool) (hf : Character (legalPerm w) f) :
    ∃ χ : Gate → Bool, respects w χ ∧ ∀ gs (hv : All (Gate.valid w) gs), signature χ gs=f (wordPerm w gs hv) := by
  refine ⟨pureGateChar w f,?_,read_character_on_word w f hf⟩
  intro l r hl hr he
  rw [read_character_on_word w f hf l hl,read_character_on_word w f hf r hr]
  apply congrArg f
  apply FiniteMap.ext_map
  intro x
  exact (wordPerm_apply w l hl x).trans ((congrArg (fun v => action w v x) he).trans (wordPerm_apply w r hr x).symm)

#print axioms pure_gate_character

end Rule30Control
