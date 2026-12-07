import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073824 (j : Fin 96) (h : (73824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73824 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4724801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1328923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1329067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73840 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7088737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73846 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3544657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 886189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73852 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1772473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73854 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1181681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73858 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5317849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73864 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 590921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73872 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1181969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73882 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3989683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73894 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 591161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73896 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1182353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 443419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73906 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3990979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 886909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73914 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 886981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73918 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9461633)⟩
end Erdos203Work.SmallBound
