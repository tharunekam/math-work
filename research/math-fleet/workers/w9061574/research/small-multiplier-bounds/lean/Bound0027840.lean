import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027840 (j : Fin 96) (h : (27840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27846 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1002493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27856 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 222857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 501463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 668713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 222953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27870 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 445937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27874 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2007001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 501967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27888 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1506007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27904 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 223241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 223337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 335029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 335077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27924 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 502651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 335149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 335173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55871)⟩
end Erdos203Work.SmallBound
