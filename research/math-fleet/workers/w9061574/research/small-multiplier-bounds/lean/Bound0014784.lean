import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014784 (j : Fin 96) (h : (14784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14788 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 14374909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14796 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 710257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14808 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 355417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 355513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14814 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 266671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14818 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 5690497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14820 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 237137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14826 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 237233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14836 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1602397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 178117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14848 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 475169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 178261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14856 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 802279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 267643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14872 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1427809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 178501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29759)⟩
end Erdos203Work.SmallBound
