import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073152 (j : Fin 96) (h : (73152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 877837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73156 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1755769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 877909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73168 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3951127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1317079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73174 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2341601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 878173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 878197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73188 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3513073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1756633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73198 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 585593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73200 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 878413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73204 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1317691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1317727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 878629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73224 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1171601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 878749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73230 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2636317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73234 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 585881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73236 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1318267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 878893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73246 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15821353)⟩
end Erdos203Work.SmallBound
