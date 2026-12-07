import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075936 (j : Fin 96) (h : (75936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75948 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4101247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 911437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75954 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4101571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75958 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3646033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1367299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75964 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 607721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75966 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4861889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75972 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1215569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75984 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10941841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75988 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1823737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 911893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75994 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 607961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75996 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4103839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76006 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1368127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1368163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76020 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1216337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76026 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1216433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152063)⟩
end Erdos203Work.SmallBound
