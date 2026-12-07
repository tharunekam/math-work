import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019296 (j : Fin 96) (h : (19296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19306 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2780209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19320 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 309137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19332 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 463993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 464089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19338 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 464137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 232117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19344 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 309521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 116107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 309713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 232357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 154937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19374 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1395001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 232549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19380 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 930289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19384 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 155081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38783)⟩
end Erdos203Work.SmallBound
