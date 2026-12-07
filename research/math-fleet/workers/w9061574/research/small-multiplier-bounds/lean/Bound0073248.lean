import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073248 (j : Fin 96) (h : (73248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 878989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 586121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73266 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1172273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73276 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1318987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73278 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1319023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73282 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1758793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73284 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10553041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73288 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2345249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 879493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 439771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73296 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1759129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73306 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 586457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 879709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73312 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7038049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73320 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1319779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73324 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 586601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2639773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 879973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73332 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3959983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73342 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1760233)⟩
end Erdos203Work.SmallBound
