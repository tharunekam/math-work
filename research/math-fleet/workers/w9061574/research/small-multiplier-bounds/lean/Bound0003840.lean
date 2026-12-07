import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003840 (j : Fin 96) (h : (3840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 46093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3846 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 61553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3858 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 46309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 92857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3876 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 186097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 46573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3882 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 62129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3886 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 497537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3888 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 70003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3892 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 124577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 31193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3900 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 62417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3912 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 46957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 31337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3918 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 94057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3924 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 62801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 47149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3930 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 62897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3934 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 31481)⟩
end Erdos203Work.SmallBound
