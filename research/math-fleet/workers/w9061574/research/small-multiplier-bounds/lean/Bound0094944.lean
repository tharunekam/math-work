import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094944 (j : Fin 96) (h : (94944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94948 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5127247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94950 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9115297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94956 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1519313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94960 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3038753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94966 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5128219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 759833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94984 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 759881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1709767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1139917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2280073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95004 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1710091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95008 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5130487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1710199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1710307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 760169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95026 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3420973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95032 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3041057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95038 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10264213)⟩
end Erdos203Work.SmallBound
