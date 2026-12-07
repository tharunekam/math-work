import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011904 (j : Fin 96) (h : (11904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11904 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 285721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11910 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 190577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11922 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 190769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 143197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11934 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11946 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 430093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11956 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 430453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11962 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 646003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11964 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 191441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 143629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11970 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 143653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11974 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 95801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11976 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 215587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 215767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11988 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 575473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11992 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 383777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11998 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 215983)⟩
end Erdos203Work.SmallBound
