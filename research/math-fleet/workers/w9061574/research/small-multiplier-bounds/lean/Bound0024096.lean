import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024096 (j : Fin 96) (h : (24096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 289213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24102 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2313889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24106 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1301779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 289309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24112 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 868069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 289453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 289573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24132 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 386129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24136 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2317153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 289717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24150 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 434719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 434827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 289957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24166 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 193337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24168 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1740169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24172 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 773537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24174 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 435151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 193433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24180 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 870517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48383)⟩
end Erdos203Work.SmallBound
