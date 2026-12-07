import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014112 (j : Fin 96) (h : (14112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14116 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 508213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14122 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 451937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14128 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 762967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 339289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 113177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14154 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 254791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 255007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 85027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14172 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 226769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 113417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14178 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 340297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 170197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14184 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 680881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14188 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 113513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 85147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 170341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14196 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 227153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 85243)⟩
end Erdos203Work.SmallBound
