import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040992 (j : Fin 96) (h : (40992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 492061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 738163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41010 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2952793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41016 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 656273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 492253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 738487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 492421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41038 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 7879489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41046 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 656753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41050 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 738919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41058 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 985417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 492757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 492853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41074 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 492901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41082 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 985993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246523)⟩
end Erdos203Work.SmallBound
