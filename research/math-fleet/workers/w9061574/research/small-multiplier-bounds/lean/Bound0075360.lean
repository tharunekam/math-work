import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075360 (j : Fin 96) (h : (75360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1356499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75366 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16279273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75376 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7236193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75378 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1809097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75384 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7236961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 904693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75396 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1206353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75400 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 603209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75402 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1206449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75408 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 28957057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75414 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2714941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75418 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1810057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 905053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 603401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75426 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3620497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 905197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75436 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3620977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 905269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75442 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2414177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1358083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 905413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452731)⟩
end Erdos203Work.SmallBound
