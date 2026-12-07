import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100128 (j : Fin 96) (h : (100128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100128 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6408257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100132 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3604789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100134 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9612961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1802503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100140 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9613537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100144 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3605221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1201813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100152 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2403673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100156 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3605653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1201909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100164 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4807921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1202029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100170 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1602737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100176 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1602833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100182 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1602929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100186 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5410099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1202269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1202317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100194 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1803511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1803583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100206 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3607453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 400853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2405209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1202629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601339)⟩
end Erdos203Work.SmallBound
