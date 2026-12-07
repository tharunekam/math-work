import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025440 (j : Fin 96) (h : (25440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25440 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 7327009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 305413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25452 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 407249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 203657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25462 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 611113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 611257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25470 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2445217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25476 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 407633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25480 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 917317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 203897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25494 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2447521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25498 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 611977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25500 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1836073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25504 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 459091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 459127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 306157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 204137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25530 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 408497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51071)⟩
end Erdos203Work.SmallBound
