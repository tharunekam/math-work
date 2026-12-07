import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046368 (j : Fin 96) (h : (46368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 556477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46374 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2226001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46378 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6678577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 556573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46384 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1669861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46386 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 742193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46392 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 742289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46396 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 371177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 556789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46402 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7517287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46408 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3341449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46410 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 835399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46420 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2228209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46422 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46428 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1114297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 371513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46440 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2229169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46450 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5945729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46458 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2508787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92927)⟩
end Erdos203Work.SmallBound
