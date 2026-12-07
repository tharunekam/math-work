import EnumCodes
import PaletteReflect

namespace EFL11.PaletteCheck
open EFL11.Cyclic

/-- The three points associated with a stored lexicographic triangle code. -/
def decodeBlock (i : Nat) : Block :=
  let (a,b,c) := E19Enum.fastDecode i
  {pointOf a, pointOf b, pointOf c}

def decodeState (s : E19Enum.State) : Finset Block := system decodeBlock s

def paletteOK (s : E19Enum.State) (labels colors : List Nat) : Bool :=
  codePalette decodeBlock s labels colors

theorem paletteOK_sound (s : E19Enum.State) (labels colors : List Nat)
    (h : paletteOK s labels colors = true) : hasPalette (decodeState s) :=
  codePalette_sound decodeBlock s labels colors h

#print axioms paletteOK_sound
end EFL11.PaletteCheck
