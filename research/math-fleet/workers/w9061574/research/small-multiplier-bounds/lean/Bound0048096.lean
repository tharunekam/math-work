import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048096 (j : Fin 96) (h : (48096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 865819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48102 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1154473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48106 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1731853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48108 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2309233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48118 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 15590557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 577453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48126 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2598859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48132 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 770129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48142 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7799167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 385193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 867007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 289039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48174 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 770801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 385433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48180 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 770897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 289111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48190 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5204629)⟩
end Erdos203Work.SmallBound
