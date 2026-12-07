import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054144 (j : Fin 96) (h : (54144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 433193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 649813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54156 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 866513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54160 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6932609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 216653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54166 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 433337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54168 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2600113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54180 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 975259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54184 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1950661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 975367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54190 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 975439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 650317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 433577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54198 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 41624833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 433673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54210 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1951597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 650581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54216 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 975907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54220 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6940289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54222 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1301353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 433817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 216917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54232 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10412737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 650869)⟩
end Erdos203Work.SmallBound
