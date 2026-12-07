import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031968 (j : Fin 96) (h : (31968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31972 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5179627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31974 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 575551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31978 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 575623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31980 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1151317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31986 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 511793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31990 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3071137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31996 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 255977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 384133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 256169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32022 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 384277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32026 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3074593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 576523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32034 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 768841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32038 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 256313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32040 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 512657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 384757)⟩
end Erdos203Work.SmallBound
