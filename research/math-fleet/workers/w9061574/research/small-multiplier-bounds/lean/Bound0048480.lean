import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048480 (j : Fin 96) (h : (48480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 581773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48484 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 581821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48490 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7855543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48496 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 387977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48498 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1163977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48504 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 873091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48508 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1164217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48510 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 776177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48514 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 582181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48520 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 388169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48526 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1746973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48528 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3105857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 291199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 388313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 873739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 291271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 776753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1165273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48556 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1748053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 874063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48564 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 582781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48568 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6993937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 582853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97151)⟩
end Erdos203Work.SmallBound
