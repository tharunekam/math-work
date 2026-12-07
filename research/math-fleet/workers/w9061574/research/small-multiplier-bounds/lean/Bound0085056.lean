import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085056 (j : Fin 96) (h : (85056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1531027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85068 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13781179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85072 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2722337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85078 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 680633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1020973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85084 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 680681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85086 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1531567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1021093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85092 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2042233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85098 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1021261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 680873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1021333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1532107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85122 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3064429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85126 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1532287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85128 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4596967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1532611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85146 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1362353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510907)⟩
end Erdos203Work.SmallBound
