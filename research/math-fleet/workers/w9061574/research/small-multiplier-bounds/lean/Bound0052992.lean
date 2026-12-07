import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052992 (j : Fin 96) (h : (52992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53002 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2862163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 636061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 636133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53022 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 636277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53026 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6787457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53032 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1697057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53038 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 424313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 954847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53056 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6791297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53058 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 955063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53062 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1910269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 636781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 636829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53070 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10189633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53074 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 424601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53076 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2866159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 636997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318523)⟩
end Erdos203Work.SmallBound
