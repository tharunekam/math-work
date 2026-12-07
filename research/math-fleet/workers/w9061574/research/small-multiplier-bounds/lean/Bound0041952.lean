import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041952 (j : Fin 96) (h : (41952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41952 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 671249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41956 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1006969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41958 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4531573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41962 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1510669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41964 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41970 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 503653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41974 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 755551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41976 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 671633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41982 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 671729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41986 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 335897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 503869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 503989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42000 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4032097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 756199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42012 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42016 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1008409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42018 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2269027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42030 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1513117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42034 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2017681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 756739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42042 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 8072257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252283)⟩
end Erdos203Work.SmallBound
