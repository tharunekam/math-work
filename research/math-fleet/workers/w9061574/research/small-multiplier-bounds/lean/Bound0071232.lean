import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071232 (j : Fin 96) (h : (71232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71232 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1709593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71242 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 27357313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71244 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1139921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71248 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3419953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71250 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7695109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71254 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 570041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1282627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71260 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6841057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71266 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1282807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 855229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 855373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71290 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 570329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71292 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2566549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71296 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 27378049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1283383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 855733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 855781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1283707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 570569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71326 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3423697)⟩
end Erdos203Work.SmallBound
