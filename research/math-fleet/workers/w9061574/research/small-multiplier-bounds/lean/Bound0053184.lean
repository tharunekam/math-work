import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053184 (j : Fin 96) (h : (53184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 957331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 638269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53200 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 425609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 638437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1276969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 638581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 638629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53224 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53236 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 15332257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53238 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3833209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53248 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2875447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 958519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53254 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1704161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 639157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53266 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 958807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53268 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 958843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53274 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1278601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 426233)⟩
end Erdos203Work.SmallBound
