import EnumPalette

namespace EFL11.PaletteCheck
open EFL11.Cyclic
abbrev Witness := Nat × List Nat

def checkBatch (orders : Array (List Nat)) : List E19Enum.State → List Witness → Bool
  | [], [] => true
  | s :: ss, w :: ws => paletteOK s (orders[w.1]?.getD []) w.2 && checkBatch orders ss ws
  | _, _ => false

theorem checkBatch_sound (orders : Array (List Nat)) (states : List E19Enum.State)
    (witnesses : List Witness) (hc : checkBatch orders states witnesses = true) :
    ∀ s ∈ states, hasPalette (decodeState s) := by
  induction states generalizing witnesses with
  | nil => simp
  | cons a rest ih =>
    cases witnesses with
    | nil => simp [checkBatch] at hc
    | cons w ws =>
      simp only [checkBatch, Bool.and_eq_true] at hc
      intro s hs
      rcases List.mem_cons.mp hs with rfl | tail
      · exact paletteOK_sound _ _ _ hc.1
      · exact ih ws hc.2 s tail

#print axioms checkBatch_sound
end EFL11.PaletteCheck
