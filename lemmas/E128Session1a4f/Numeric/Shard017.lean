import E128Session1a4f.Numeric.Common

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace E128Session1a4f.Numeric.Shard017
open E128Session1a4f.Compact



-- Source packet SHA256 ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58; exact subtree path 110010.


def rootSystem : LinearSystem 28 := ((((((baseSystem).append ((fun i => -(tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]) i)) ((-(20)))).append ((fun i => -(tab [0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1]) i)) ((-(20)))).append (tab [1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1]) (20)).append (tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]) (20)).append ((fun i => -(tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]) i)) ((-(20)))).append (tab [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0]) (20)


def leaf0_low0 : Dual 28 := { den := 1, massCoeff := 0, terms := 1, row := tab [0], coeff := tab [1] }

def leaf0_high0 : Dual 28 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf0_low1 : Dual 28 := { den := 1, massCoeff := 0, terms := 2, row := tab [0, 20], coeff := tab [1, 1] }

def leaf0_high1 : Dual 28 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf0_low2 : Dual 28 := { den := 1, massCoeff := -1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf0_high2 : Dual 28 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf0_low3 : Dual 28 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf0_high3 : Dual 28 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf0_data : Leaf 28 := {
  den := 2706285
  productCount := 57
  products := tab [⟨0, 17, 203550⟩, ⟨0, 41, 869190⟩, ⟨2, 14, 934740⟩, ⟨4, 17, 110214⟩, ⟨4, 34, 170920⟩, ⟨5, 24, 708690⟩, ⟨5, 27, 203550⟩, ⟨5, 39, 429150⟩, ⟨10, 32, 388440⟩, ⟨12, 25, 241350⟩, ⟨12, 26, 443820⟩, ⟨13, 15, 490320⟩, ⟨13, 17, 755652⟩, ⟨13, 32, 343950⟩, ⟨14, 14, 3497340⟩, ⟨14, 17, 179088⟩, ⟨14, 18, 1294260⟩, ⟨14, 22, 770850⟩, ⟨14, 23, 2194950⟩, ⟨14, 27, 974400⟩, ⟨14, 28, 934740⟩, ⟨14, 32, 1066410⟩, ⟨14, 34, 232560⟩, ⟨14, 39, 974400⟩, ⟨14, 41, 3375540⟩, ⟨15, 40, 369990⟩, ⟨17, 19, 493716⟩, ⟨17, 24, 440574⟩, ⟨17, 29, 510648⟩, ⟨17, 30, 509514⟩, ⟨17, 34, 73932⟩, ⟨17, 38, 110214⟩, ⟨18, 22, 203550⟩, ⟨18, 33, 306120⟩, ⟨19, 23, 461190⟩, ⟨19, 32, 492120⟩, ⟨19, 34, 1417350⟩, ⟨19, 41, 848520⟩, ⟨20, 34, 1669900⟩, ⟨20, 40, 114360⟩, ⟨22, 23, 264510⟩, ⟨22, 26, 203550⟩, ⟨22, 40, 637200⟩, ⟨22, 41, 665640⟩, ⟨23, 37, 264510⟩, ⟨23, 40, 54090⟩, ⟨23, 41, 371100⟩, ⟨25, 32, 728400⟩, ⟨26, 26, 439830⟩, ⟨26, 33, 481440⟩, ⟨26, 36, 264510⟩, ⟨27, 34, 203550⟩, ⟨29, 32, 343950⟩, ⟨29, 34, 1160230⟩, ⟨30, 34, 395310⟩, ⟨32, 35, 65850⟩, ⟨34, 38, 374470⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 4
  halves := tab [⟨⟨1336, 11⟩, 675030, leaf0_low0, leaf0_high0⟩, ⟨⟨3128, 8⟩, 1553970, leaf0_low1, leaf0_high1⟩, ⟨⟨6640, 3⟩, 56910, leaf0_low2, leaf0_high2⟩, ⟨⟨9735, 3⟩, 420375, leaf0_low3, leaf0_high3⟩] }

def tree0 : ProofTree 28 := .leaf leaf0_data

theorem checked0 : CheckTree rootSystem graph tree0 := by decide +kernel

def tree : ProofTree 28 := tree0

theorem checked : CheckTree rootSystem graph tree := checked0


end E128Session1a4f.Numeric.Shard017
