import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091200 (j : Fin 96) (h : (91200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91200 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1459217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1094461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 364829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 364853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91216 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 729737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1094629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91222 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4926043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1094701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91228 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4926367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91236 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1459793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91240 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1642339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91242 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5839553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 364997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91252 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8760289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91264 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2190361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1095349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91282 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2921057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91284 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4381681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1095541)⟩
end Erdos203Work.SmallBound
