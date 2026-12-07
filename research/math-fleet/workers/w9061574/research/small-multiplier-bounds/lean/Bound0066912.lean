import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066912 (j : Fin 96) (h : (66912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66912 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1605913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1204507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 401539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 401551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66928 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3212593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 401587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66934 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 535481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66940 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 535529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66942 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14459689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1205047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66952 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4820617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 803461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66960 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1071377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66964 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3616111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66966 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2410813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 401827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66976 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1607449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 803749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 267941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 803893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66994 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2411821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1205947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67000 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2144033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402043)⟩
end Erdos203Work.SmallBound
