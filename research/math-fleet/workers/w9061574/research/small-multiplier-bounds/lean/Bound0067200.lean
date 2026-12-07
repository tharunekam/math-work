import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067200 (j : Fin 96) (h : (67200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67200 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2419237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67204 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3225841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67212 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1075409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67216 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3629719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67218 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4302017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67224 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1075601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67228 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1210123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67236 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14523193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 806893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67254 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3228241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 538073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67270 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1210879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67272 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1614553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67276 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1210987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67282 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1614793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67288 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4844809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 807493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134591)⟩
end Erdos203Work.SmallBound
