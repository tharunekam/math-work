import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenNineOrbit
open Erdos132.ThirteenWordOrbit (Certificate Checked Covered representative)

def indices : List (Fin 325) := [8,14,26,36,47,48,49,52,53,55,58,60,61,62,63,64,65,66,67,69,70,71,73,74,75,76,77,78,79,81,82,83,88,91,93,96,97,98,99,122,123,144,146,148,149,150,153,154,157,158,160,161,162,168,169,171,172,180,182,209,215,236,237,238,240,241,242,243,244,245,246,247,276,287,288,289,297,304,305,315,316,317,319,320,321,322]
def Included (w : Nat) : Prop := ∃ i ∈ indices, ∃ c : Certificate, Checked w (representative i) c

theorem number : indices.length=86 ∧ indices.Nodup := by decide
theorem covered {w : Nat} (h : Included w) : Covered w := by
  obtain ⟨i,_,c,cert⟩ := h
  exact ⟨i,c,cert⟩
end Erdos132.ThirteenNineOrbit
#print axioms Erdos132.ThirteenNineOrbit.number
#print axioms Erdos132.ThirteenNineOrbit.covered
