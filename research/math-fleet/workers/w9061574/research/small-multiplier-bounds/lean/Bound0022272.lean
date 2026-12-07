import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022272 (j : Fin 96) (h : (22272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 267277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22276 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 534649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22278 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 534697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22282 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 802189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 267493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22294 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 178361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 267613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22312 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 803269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 267829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22320 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1607113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22330 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 401959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22336 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 178697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 268069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22350 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1072849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22356 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2414557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22360 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 178889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22362 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 357809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22366 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 805213)⟩
end Erdos203Work.SmallBound
