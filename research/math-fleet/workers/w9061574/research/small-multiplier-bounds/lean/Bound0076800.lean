import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076800 (j : Fin 96) (h : (76800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76800 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1382419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 307253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 307277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76822 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1843753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 307301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76828 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 614633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76836 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 37342783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76840 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 614729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76846 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1844329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 307397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 922261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 922333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1229873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76876 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1845049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 922549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76884 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16607161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76888 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14762689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76890 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8304229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76894 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 615161)⟩
end Erdos203Work.SmallBound
