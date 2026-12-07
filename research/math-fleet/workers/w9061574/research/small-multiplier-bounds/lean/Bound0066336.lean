import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066336 (j : Fin 96) (h : (66336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66340 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2388277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66346 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1592329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 796189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66354 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9555121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66358 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1194463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66360 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7166989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66364 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1592761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66366 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2389213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 531017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66378 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 12744769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66382 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 28677457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66388 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2124449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66394 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1593481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66396 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4249409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66406 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2390653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66408 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3586087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66412 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4781737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66414 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 531353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 797053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132863)⟩
end Erdos203Work.SmallBound
