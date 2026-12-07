import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093888 (j : Fin 96) (h : (93888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1126669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93894 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2253481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 751193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93900 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1690219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1126861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93906 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4507537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93912 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3380869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 563503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1127029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93922 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18033217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 563551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1127149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 563587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 563623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93946 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2254729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93948 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13528657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1127461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93958 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5073787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93960 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1503377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93966 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1503473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93970 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1691479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93972 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15223627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93976 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3383173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93978 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4510993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93982 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6766777)⟩
end Erdos203Work.SmallBound
