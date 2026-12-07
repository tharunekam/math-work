import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056928 (j : Fin 96) (h : (56928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 683149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56932 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1821857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56934 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3643841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56938 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 455513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 227789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 683437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56958 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1367017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56962 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8202673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56964 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1367161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1025443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56982 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1367593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1025767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1025803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 341959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56994 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1025911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56998 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 455993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57000 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2736049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57004 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1368121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57006 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1026127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1026199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 684157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57016 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3078919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57022 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4105657)⟩
end Erdos203Work.SmallBound
