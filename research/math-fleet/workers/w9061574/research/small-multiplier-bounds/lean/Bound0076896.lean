import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076896 (j : Fin 96) (h : (76896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 307589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76902 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4152763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76908 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 29533057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76914 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3691921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 923029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 923053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76924 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 615401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76926 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 24924349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76930 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 615449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 307733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 615497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76938 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11079217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76944 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 923341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76948 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1846777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76956 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1231313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1385299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76962 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4925633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76968 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11083537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76974 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 923701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 615833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76984 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1847641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1385767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76990 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3695569)⟩
end Erdos203Work.SmallBound
