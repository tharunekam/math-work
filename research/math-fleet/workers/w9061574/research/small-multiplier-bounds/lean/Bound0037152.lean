import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037152 (j : Fin 96) (h : (37152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 297257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 891817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37168 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 892057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 446053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37186 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1784977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37188 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 14280577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37192 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1190177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 446389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37210 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 446533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 669943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37224 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 670051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37228 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 297833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 446773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 446893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1340749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 670447)⟩
end Erdos203Work.SmallBound
