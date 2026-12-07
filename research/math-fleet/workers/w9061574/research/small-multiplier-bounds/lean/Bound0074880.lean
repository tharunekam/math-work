import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074880 (j : Fin 96) (h : (74880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1347967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 898717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74896 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3595057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74898 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10785457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74904 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1198481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74908 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 599273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74910 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5393593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74914 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 599321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1348507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74920 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7192417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74922 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2697229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 899149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 899221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74938 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 599513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74940 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1348939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74946 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1798729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 899413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74952 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4796993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 599657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74958 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4047787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74962 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10794673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74964 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74970 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12145303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449851)⟩
end Erdos203Work.SmallBound
