import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035520 (j : Fin 96) (h : (35520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 426253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35524 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 284201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35526 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 568433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35530 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2558233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35532 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 852793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35542 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 853033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 426541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35548 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1137569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 426661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35556 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 568913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35560 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 284489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 426757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35566 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3841237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35568 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5121937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35574 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 569201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35578 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 284633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 426973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35590 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 284729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35592 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 284777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35598 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5767039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35614 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427381)⟩
end Erdos203Work.SmallBound
