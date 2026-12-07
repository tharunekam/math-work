import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039360 (j : Fin 96) (h : (39360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39364 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1889521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39366 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 629873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39370 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1259873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 472477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39376 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1417573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 708823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 472597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39384 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2126791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39390 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1418077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39396 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 630353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39400 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 472837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 315257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39414 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 945961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 473101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39430 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 315449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39436 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 946489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39438 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2524097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39444 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 631121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 315593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 236707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39454 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5681521)⟩
end Erdos203Work.SmallBound
