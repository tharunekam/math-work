import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098208 (j : Fin 96) (h : (98208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1178557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 785801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98226 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 21217033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98232 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1571729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98236 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2357689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3536749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98256 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1572113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98266 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2358409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98274 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1572401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98278 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1769023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98280 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15921523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1769167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1179589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1179637)⟩
end Erdos203Work.SmallBound
