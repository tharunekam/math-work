import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078912 (j : Fin 96) (h : (78912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 315677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78922 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4261843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 315701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78928 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2525729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78930 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1262897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78936 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1894489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78946 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 631577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 947389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78954 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1421191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 947509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78960 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1263377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78966 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1263473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78970 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1421479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 315893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78976 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 631817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78978 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3790993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78988 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 631913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 947893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78996 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1263953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79002 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1264049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474043)⟩
end Erdos203Work.SmallBound
