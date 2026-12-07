import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043872 (j : Fin 96) (h : (43872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43876 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 28432297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 789823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43884 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2369791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43888 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 790003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43890 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 702257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43894 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 526741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 526837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 526909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43912 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 526957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43918 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2371627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 527053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43924 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 351401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43926 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 527173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43932 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1054393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 351497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43948 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2109553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43950 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 703217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 527533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263803)⟩
end Erdos203Work.SmallBound
