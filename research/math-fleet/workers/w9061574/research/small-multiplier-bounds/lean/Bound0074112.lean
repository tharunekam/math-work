import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074112 (j : Fin 96) (h : (74112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74112 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10672273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1334107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 889501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74128 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1779097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74130 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5337433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1334467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74140 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2669077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74148 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4745537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74152 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2372897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74154 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2669581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74158 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 593273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 444967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 890053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74176 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2670373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74178 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14242369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74188 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 593513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74190 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14244673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74194 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2671021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 445183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 890437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1780969)⟩
end Erdos203Work.SmallBound
