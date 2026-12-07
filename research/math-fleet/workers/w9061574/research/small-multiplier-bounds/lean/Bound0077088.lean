import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077088 (j : Fin 96) (h : (77088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77088 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4933697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 925117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 616793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77112 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11104273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77116 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4164319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77118 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4164427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77128 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1388323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77130 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3702289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77134 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 925621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1388467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77140 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 617129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77146 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2777293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77152 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14813377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77158 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 617273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77160 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1234577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77164 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2469281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77170 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 617369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77172 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 926077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77176 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9878657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77178 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11113777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77182 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1852393)⟩
end Erdos203Work.SmallBound
