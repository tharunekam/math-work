import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051168 (j : Fin 96) (h : (51168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51168 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2763127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51172 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1228153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 614101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51180 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 818897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 921331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51192 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1842949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51196 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4914913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51208 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3687049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51214 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 921871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51216 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 819473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51220 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 409769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 409817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51234 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 819761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 922303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 614893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51246 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2459857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51252 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2767663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2460433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51262 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2768203)⟩
end Erdos203Work.SmallBound
