import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056640 (j : Fin 96) (h : (56640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56640 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9175843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56644 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 453161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1019647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 679837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56658 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 226637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1020043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56674 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1360201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56682 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 906929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56686 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3061099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56688 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1360537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56692 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4081897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56694 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 680341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56698 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1020583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56700 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 907217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56704 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 453641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56706 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5443873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56712 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5444449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 453737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56718 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4083769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 226901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 453833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56734 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7262081)⟩
end Erdos203Work.SmallBound
