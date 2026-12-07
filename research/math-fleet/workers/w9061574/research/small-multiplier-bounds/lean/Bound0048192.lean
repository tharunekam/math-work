import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048192 (j : Fin 96) (h : (48192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 578317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 867547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48198 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7808239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48202 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1156873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48204 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4627681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48210 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 578533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48216 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 771473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48222 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 771569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 385817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48232 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1736389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48234 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 578821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48240 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1736677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48244 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1736821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48246 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1157929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48250 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1544033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 289543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 868663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48264 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 868771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 386153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48270 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2317009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 868951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48276 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3089729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48280 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 386249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 386297)⟩
end Erdos203Work.SmallBound
