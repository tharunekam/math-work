import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014208 (j : Fin 96) (h : (14208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 170509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 170557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14214 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 682321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14220 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 227537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 170701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14232 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 227729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14236 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 683377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14242 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 769123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14244 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 512821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14250 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1026073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 85531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14256 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 228113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14260 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 114089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14262 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2053873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14266 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2054449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14274 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 10963201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14280 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 514117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14290 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 114329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 114377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14298 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 343177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28607)⟩
end Erdos203Work.SmallBound
