import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097056 (j : Fin 96) (h : (97056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97056 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1552913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97060 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1747099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97066 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 47174563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97072 6) h)
  · exact ⟨9,1,(by norm_num1 : Nat.Prime 149104129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97078 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4659793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97080 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6989833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 582511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97086 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4660177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97090 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 776729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97096 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5243239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1165189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97102 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2330473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97104 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1747891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2330617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97110 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6991993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 582691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97116 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1553873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 582727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97122 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2330953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 582763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97128 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2331097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1748503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97140 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6994153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1748611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97146 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1748647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97150 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 777209)⟩
end Erdos203Work.SmallBound
