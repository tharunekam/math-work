import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038112 (j : Fin 96) (h : (38112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38112 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 609809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38116 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 304937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38118 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 686143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38122 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 12351853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 686359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38134 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 457621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38136 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 610193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 457837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38154 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1831441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38158 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 686863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38160 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6182083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 457981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38172 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2748457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38176 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1832497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 687331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38190 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 611057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38196 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1833457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38202 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5501233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38206 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2063179)⟩
end Erdos203Work.SmallBound
