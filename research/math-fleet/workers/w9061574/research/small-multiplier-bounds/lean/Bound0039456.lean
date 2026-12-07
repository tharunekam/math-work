import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039456 (j : Fin 96) (h : (39456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39456 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 946969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 473533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39466 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3788833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39472 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5684113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 710623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39480 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1421317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39484 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 315881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39486 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3790753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39492 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 631889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39498 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2132947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39504 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 632081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39508 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 316073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39516 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 632273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39522 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2134243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 711523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39532 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2846377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39538 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1265249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39540 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1897969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79103)⟩
end Erdos203Work.SmallBound
