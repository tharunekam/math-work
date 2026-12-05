import BinaryRows

namespace Green14Packed.Sweep.RowExclusions.Binary1146
open Green14Packed.Sweep.Iteration

def pins : List (Fin 218 × Bool) := [(118,true),(217,true),(108,false),(109,false),(110,false),(111,false),(112,false),(113,false),(114,false),(115,false),(116,false),(117,false),(103,true),(90,false),(92,false),(94,false),(96,false),(98,false),(100,true),(84,false),(85,true),(72,false),(74,false),(76,true),(43,false),(61,true),(127,false),(142,false),(148,true),(187,true),(102,true),(122,true),(129,true),(83,true)]

theorem forceOneBlue {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (colors : agrees c pins) : c 1 = false := by
  have r61 : c 61 = true := colors (61,true) (by decide +kernel)
  have r76 : c 76 = true := colors (76,true) (by decide +kernel)
  have r83 : c 83 = true := colors (83,true) (by decide +kernel)
  have r85 : c 85 = true := colors (85,true) (by decide +kernel)
  have r100 : c 100 = true := colors (100,true) (by decide +kernel)
  have r102 : c 102 = true := colors (102,true) (by decide +kernel)
  have r103 : c 103 = true := colors (103,true) (by decide +kernel)
  have r118 : c 118 = true := colors (118,true) (by decide +kernel)
  have r122 : c 122 = true := colors (122,true) (by decide +kernel)
  have r129 : c 129 = true := colors (129,true) (by decide +kernel)
  have r148 : c 148 = true := colors (148,true) (by decide +kernel)
  have r187 : c 187 = true := colors (187,true) (by decide +kernel)
  have r217 : c 217 = true := colors (217,true) (by decide +kernel)
  have b49 := tripleForcesBlue nr 118 187 49 (by decide +kernel) r118 r187
  have b56 := tripleForcesBlue nr 148 102 56 (by decide +kernel) r148 r102
  have b63 := tripleForcesBlue nr 103 83 63 (by decide +kernel) r103 r83
  have b70 := tripleForcesBlue nr 100 85 70 (by decide +kernel) r100 r85
  have b77 := tripleForcesBlue nr 103 129 77 (by decide +kernel) r103 r129
  have b81 := tripleForcesBlue nr 85 83 81 (by decide +kernel) r85 r83
  have b84 : c 84 = false := colors (84,false) (by decide +kernel)
  have b86 := tripleForcesBlue nr 118 102 86 (by decide +kernel) r118 r102
  have b91 := tripleForcesBlue nr 76 61 91 (by decide +kernel) r76 r61
  have b96 : c 96 = false := colors (96,false) (by decide +kernel)
  have b98 : c 98 = false := colors (98,false) (by decide +kernel)
  have b101 := tripleForcesBlue nr 103 102 101 (by decide +kernel) r103 r102
  have b105 := tripleForcesBlue nr 61 83 105 (by decide +kernel) r61 r83
  have b106 := tripleForcesBlue nr 103 100 106 (by decide +kernel) r103 r100
  have b110 : c 110 = false := colors (110,false) (by decide +kernel)
  have b111 : c 111 = false := colors (111,false) (by decide +kernel)
  have b112 : c 112 = false := colors (112,false) (by decide +kernel)
  have b115 : c 115 = false := colors (115,false) (by decide +kernel)
  have b116 : c 116 = false := colors (116,false) (by decide +kernel)
  have b119 := tripleForcesBlue nr 85 102 119 (by decide +kernel) r85 r102
  have b120 := tripleForcesBlue nr 118 122 120 (by decide +kernel) r118 r122
  have b121 := tripleForcesBlue nr 103 85 121 (by decide +kernel) r103 r85
  have b125 := tripleForcesBlue nr 148 102 125 (by decide +kernel) r148 r102
  have b126 := tripleForcesBlue nr 118 122 126 (by decide +kernel) r118 r122
  have b130 := tripleForcesBlue nr 103 76 130 (by decide +kernel) r103 r76
  have b133 := tripleForcesBlue nr 118 103 133 (by decide +kernel) r118 r103
  have b135 := tripleForcesBlue nr 148 122 135 (by decide +kernel) r148 r122
  have b136 := tripleForcesBlue nr 118 100 136 (by decide +kernel) r118 r100
  have b140 := tripleForcesBlue nr 118 129 140 (by decide +kernel) r118 r129
  have b141 := tripleForcesBlue nr 103 122 141 (by decide +kernel) r103 r122
  have b145 := tripleForcesBlue nr 103 61 145 (by decide +kernel) r103 r61
  have b150 := tripleForcesBlue nr 217 83 150 (by decide +kernel) r217 r83
  have b151 := tripleForcesBlue nr 118 85 151 (by decide +kernel) r118 r85
  have b155 := tripleForcesBlue nr 103 129 155 (by decide +kernel) r103 r129
  have b160 := tripleForcesBlue nr 118 76 160 (by decide +kernel) r118 r76
  have b175 := tripleForcesBlue nr 118 61 175 (by decide +kernel) r118 r61
  apply forcesBlue
  intro assumed
  have step1 := tripleForcesBlue nr 1 83 42 (by decide +kernel) assumed r83
  have step2 := binaryRow nb 35 7 42 35 (by decide) (by decide)
    [49,56,63,70,77,84,91,98,105,112,119,126,133] ⟨b49,b56,b63,b70,b77,b84,b91,b98,b105,b112,b119,b126,b133,trivial⟩ (by decide +kernel) step1
  have step3 := tripleForcesBlue nr 35 83 131 (by decide +kernel) step2 r83
  have step4 := binaryRow nb 81 5 131 146 (by decide) (by decide)
    [81,86,91,96,101,106,111,116,121,126,136,141,151] ⟨b81,b86,b91,b96,b101,b106,b111,b116,b121,b126,b136,b141,b151,trivial⟩ (by decide +kernel) step3
  have step5 := tripleForcesBlue nr 146 122 170 (by decide +kernel) step4 r122
  have step6 := binaryRow nb 105 5 170 165 (by decide) (by decide)
    [105,110,115,120,125,130,135,140,145,150,155,160,175] ⟨b105,b110,b115,b120,b125,b130,b135,b140,b145,b150,b155,b160,b175,trivial⟩ (by decide +kernel) step5
  have step7 := tripleForcesBlue nr 165 83 1 (by decide +kernel) step6 r83
  exact step7

#print axioms forceOneBlue
end Green14Packed.Sweep.RowExclusions.Binary1146
