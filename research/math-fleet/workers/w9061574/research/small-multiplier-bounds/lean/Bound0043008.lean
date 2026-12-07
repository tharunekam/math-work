import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043008 (j : Fin 96) (h : (43008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43008 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2322487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43014 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1548541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 344153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43024 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1032601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43026 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 688433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 344249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43032 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1032793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 774667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 516517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 516589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43050 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 774919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1033369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43060 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2066929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 516757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 516829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 516877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43074 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 689201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43078 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 516949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43086 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 689393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43096 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2327239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 517189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43102 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3103417)⟩
end Erdos203Work.SmallBound
