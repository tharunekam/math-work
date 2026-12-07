import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100992 (j : Fin 96) (h : (100992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100992 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7271497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1817947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100998 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5453947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2424073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1818163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1818199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1818307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 808169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101022 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2424553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101026 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 808217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101028 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 19397569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101034 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1818631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1818703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 606247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101044 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 808361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1212613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101056 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5457079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1212709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1212781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101068 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 808553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1212853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101074 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 808601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1212973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101082 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5458483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101086 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10917397)⟩
end Erdos203Work.SmallBound
