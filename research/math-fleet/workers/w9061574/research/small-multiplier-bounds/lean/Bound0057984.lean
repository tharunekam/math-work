import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057984 (j : Fin 96) (h : (57984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57984 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1391641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57990 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1043839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57994 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8351281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1044019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 232013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 696109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 696181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1044343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 696253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58024 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 464201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 232109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 696373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58032 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3133783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58036 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1392889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58038 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2785873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58044 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1044811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58054 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1857761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58056 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 928913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 696757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 464537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58068 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1393657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58072 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3135943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116159)⟩
end Erdos203Work.SmallBound
