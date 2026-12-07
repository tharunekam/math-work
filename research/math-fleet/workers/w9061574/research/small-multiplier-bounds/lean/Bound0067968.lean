import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067968 (j : Fin 96) (h : (67968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67968 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1631257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67972 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9788113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67974 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3670651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67978 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4894489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67980 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4894633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 815821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67996 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3671839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 815989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68004 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1088081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1224163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 816133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68016 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1088273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68026 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1632649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68028 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3265393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 816469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68040 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1088657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68050 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1224919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68052 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3674863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1633369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 816709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408379)⟩
end Erdos203Work.SmallBound
