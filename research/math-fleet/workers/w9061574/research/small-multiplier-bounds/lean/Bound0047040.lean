import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047040 (j : Fin 96) (h : (47040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 846739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47044 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1693621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47052 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3387817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47056 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4517473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 564709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47062 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4518049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47068 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5083453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47076 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4519393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47086 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2260177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 565069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 376793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47100 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 753617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47104 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 376841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47106 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1695853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47110 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 376889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 565429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47122 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1130953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47124 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 848251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 565549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 848359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47134 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1508321)⟩
end Erdos203Work.SmallBound
