import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099264 (j : Fin 96) (h : (99264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99264 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9529441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 794153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99274 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 794201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99276 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2382649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99282 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3574189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1787167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99288 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2382937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99292 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2383033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99304 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9533281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 794537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99318 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2383657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1191973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99334 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5364091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1788067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99348 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7153129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99354 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2384521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198719)⟩
end Erdos203Work.SmallBound
