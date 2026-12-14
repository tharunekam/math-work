import E128Session1a4f.Numeric.Common

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace E128Session1a4f.Numeric.Pilot031
open E128Session1a4f.Compact

-- Complete signed region 0011001; no other region is covered here.
def system : LinearSystem 29 := (((((((baseSystem).append (tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]) (20)).append (tab [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) (20)).append (tab [-1, -1, -1, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, 0]) (-20)).append (tab [0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, -1, 0, 0]) (-20)).append (tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) (20)).append (tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]) (20)).append (tab [-1, -1, -1, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, -1]) (-20)

def low0 : Dual 29 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def high0 : Dual 29 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def low1 : Dual 29 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def high1 : Dual 29 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def data : Leaf 29 := {
  den := 2
  productCount := 7
  products := tab [⟨0, 15, 2⟩, ⟨7, 28, 2⟩, ⟨9, 14, 2⟩, ⟨12, 30, 2⟩, ⟨16, 16, 2⟩, ⟨16, 27, 4⟩, ⟨27, 27, 2⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 2
  halves := tab [⟨⟨13959, 3⟩, 1, low0, high0⟩, ⟨⟨7137, 4⟩, 1, low1, high1⟩] }

theorem checked : CheckLeaf system graph data := by decide +kernel

def tree : ProofTree 29 := .leaf data
theorem tree_checked : CheckTree system graph tree := checked

theorem conditional (w : W) (hw : ∀ i, 0 ≤ w i) (hs : system.Holds w) :
    Good graph w := tree_sound tree system graph tree_checked w hw hs

end E128Session1a4f.Numeric.Pilot031
