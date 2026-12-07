import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090336 (j : Fin 96) (h : (90336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1084093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90348 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1626283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1084309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90370 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11567489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1084477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90378 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5784257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90390 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1446257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90396 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1446353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90400 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 723209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90402 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1446449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 723257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2169913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1084981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 723353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1085053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1446833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542587)⟩
end Erdos203Work.SmallBound
