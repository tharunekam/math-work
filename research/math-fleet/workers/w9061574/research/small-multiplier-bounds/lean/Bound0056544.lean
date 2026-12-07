import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056544 (j : Fin 96) (h : (56544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 678541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56548 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 452393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56556 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2714737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 678757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56566 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 452537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 678829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 678901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 905297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56586 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 14486273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56590 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 12223657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56592 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2037349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 226397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56602 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1811297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 452873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 679333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56614 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 679381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56616 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1358809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1358953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56626 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2038573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56628 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1359097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113279)⟩
end Erdos203Work.SmallBound
