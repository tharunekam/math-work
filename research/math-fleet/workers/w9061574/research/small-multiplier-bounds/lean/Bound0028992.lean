import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028992 (j : Fin 96) (h : (28992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28992 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 463889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28996 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 25053409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 347989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29004 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 464081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 232073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29016 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1044613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29022 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1857473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29026 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 232217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 522523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 522703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29040 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1393969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29044 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 522811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29050 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 232409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 348637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29056 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 232457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 348709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 348757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29064 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 465041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29068 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 11162497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29070 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1046557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 523387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29082 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 697993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29086 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1047133)⟩
end Erdos203Work.SmallBound
