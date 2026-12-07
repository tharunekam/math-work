import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060384 (j : Fin 96) (h : (60384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 724621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60408 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1449817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60412 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5799649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60414 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2174941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1087543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60420 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9788203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60426 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1087687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60436 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1450489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60438 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1087903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 725317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60454 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3264571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60460 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13059577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60462 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13060009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1088407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 725749)⟩
end Erdos203Work.SmallBound
