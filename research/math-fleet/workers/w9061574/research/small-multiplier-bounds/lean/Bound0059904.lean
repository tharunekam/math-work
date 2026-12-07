import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059904 (j : Fin 96) (h : (59904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59904 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 958481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59908 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1437817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59910 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 958577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59916 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 958673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59920 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2157157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 359539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 359563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 719149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 359599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59934 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8630641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59938 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 479513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59940 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6473629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59946 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1438729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 719413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 359719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59956 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1079227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59958 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1439017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 719557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59964 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1439161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 479753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59970 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4317913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 359851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59976 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3838529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59986 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2159533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1439833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59994 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 719941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 719989)⟩
end Erdos203Work.SmallBound
