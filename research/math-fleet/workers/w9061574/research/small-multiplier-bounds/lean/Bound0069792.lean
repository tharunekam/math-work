import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069792 (j : Fin 96) (h : (69792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1256383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69804 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69814 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 558521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1256887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69832 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5027977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 838021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 838069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 419047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69844 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 838141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69846 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1117553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1676569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1257463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1676713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 419191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69868 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69870 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7546069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69874 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 559001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69876 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1257787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69880 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 559049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69882 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 838597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69886 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 33965083)⟩
end Erdos203Work.SmallBound
