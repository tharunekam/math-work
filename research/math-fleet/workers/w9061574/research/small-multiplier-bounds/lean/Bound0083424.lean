import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083424 (j : Fin 96) (h : (83424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83428 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1501723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83436 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12014929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83440 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2670113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83442 6) h)
  · exact ⟨7,3,(by norm_num1 : Nat.Prime 288379009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 667577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1001389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83460 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4006129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83464 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1502407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83470 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 667769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83476 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 667817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83478 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2003497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1001941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 668009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1002109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83512 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2004313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83514 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1336241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167039)⟩
end Erdos203Work.SmallBound
