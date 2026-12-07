import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058560 (j : Fin 96) (h : (58560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 702733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58566 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2811217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58576 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2108773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58588 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6327613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58590 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1054639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58596 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5625313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58602 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 50632993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 703309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58612 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 703357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58630 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1055359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58632 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 938129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58636 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 12665593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58638 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1055503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58644 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1055611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58648 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 469193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58650 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5630497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351931)⟩
end Erdos203Work.SmallBound
