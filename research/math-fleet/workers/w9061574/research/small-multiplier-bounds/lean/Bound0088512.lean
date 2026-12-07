import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088512 (j : Fin 96) (h : (88512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 531079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 531103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88518 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2124457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88522 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2124553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88524 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2124601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1062349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88530 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1416497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88534 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2124841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88540 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 708329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88542 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4781323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88546 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1593847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88548 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4250353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2125273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 531331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88558 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 708473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88560 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1416977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1594207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88570 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 708569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1062877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1594387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88584 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2126041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88588 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2834849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 531547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 531571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88596 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2126329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1063213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88602 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1417649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88606 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 708857)⟩
end Erdos203Work.SmallBound
