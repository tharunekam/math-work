import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052512 (j : Fin 96) (h : (52512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 315103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 630229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52522 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2836243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 630349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52530 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2521489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 315223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 315247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52546 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2522257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 630589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52554 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1261321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 630709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 630733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52564 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 420521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 946207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52570 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52572 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1892629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52576 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1892773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52584 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3365441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52588 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10097089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 315547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52594 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1262281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52596 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2840239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52600 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 420809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52602 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3787417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 315643)⟩
end Erdos203Work.SmallBound
