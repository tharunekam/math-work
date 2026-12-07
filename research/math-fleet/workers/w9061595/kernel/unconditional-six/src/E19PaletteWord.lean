import EnumPalette
import E19OrderTable

namespace E19Data
open EFL11.Cyclic EFL11.PaletteCheck

def wordOK (d w : Nat) : Bool :=
  let witness := witnessWord d w
  paletteOK (stateWord d w) (orderAt witness.1) witness.2

theorem wordOK_sound (d w : Nat) (h : wordOK d w = true) :
    hasPalette (decodeState (stateWord d w)) :=
  paletteOK_sound _ _ _ h

theorem words_sound (d : Nat) (ws : Array Nat)
    (hc : ws.toList.all (wordOK d) = true) :
    ∀ s ∈ stateArray d ws, hasPalette (decodeState s) := by
  intro s hs
  change s ∈ ws.map (stateWord d) at hs
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp hs
  apply wordOK_sound
  exact List.all_eq_true.mp hc w (by simpa using hw)

#print axioms words_sound
end E19Data
