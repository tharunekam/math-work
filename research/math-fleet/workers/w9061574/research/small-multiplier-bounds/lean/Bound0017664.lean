import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017664 (j : Fin 96) (h : (17664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17664 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 317971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17670 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1696417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17674 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 636301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17682 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2864647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17688 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 318403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17692 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2866267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17694 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 283121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 424777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 212461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 141833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 283697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17740 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 319339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 212917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17746 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 638893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17748 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17758 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 568289)⟩
end Erdos203Work.SmallBound
