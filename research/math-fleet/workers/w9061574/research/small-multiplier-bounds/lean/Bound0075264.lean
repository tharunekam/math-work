import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075264 (j : Fin 96) (h : (75264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75264 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1806361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 602153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75270 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1204337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75280 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2408993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75288 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12196819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75298 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1807177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 903613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75306 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7229473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75310 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 602489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75318 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1355743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75324 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5423401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75334 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1808041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75340 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 602729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 904117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1808377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 602873)⟩
end Erdos203Work.SmallBound
