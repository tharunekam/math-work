import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010464 (j : Fin 96) (h : (10464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10476 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 167633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10482 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 167729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10486 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 188767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 251833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 188983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 126013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 189127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 126229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10522 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1515313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10530 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 189559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10536 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 379333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 126517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 84377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 190063)⟩
end Erdos203Work.SmallBound
