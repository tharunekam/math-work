import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005664 (j : Fin 96) (h : (5664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5664 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 90641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 102043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 68053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5680 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 102259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5682 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 136393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5688 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 136537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5700 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 205237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5706 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 205453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 45833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5730 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 550177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5736 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 826129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5748 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 103483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11519)⟩
end Erdos203Work.SmallBound
