import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074016 (j : Fin 96) (h : (74016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74016 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3996919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74022 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1184369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74026 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 592217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 888397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74034 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1332631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 888493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1332847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1777513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 888781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74070 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5333113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 888997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 889069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74092 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2667349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74094 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4742081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 889261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74106 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4001779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1333999)⟩
end Erdos203Work.SmallBound
