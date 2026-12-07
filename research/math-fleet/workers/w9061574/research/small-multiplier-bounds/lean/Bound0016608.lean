import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016608 (j : Fin 96) (h : (16608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16608 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1062977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16614 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 265841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 132953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16620 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 199453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16624 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 199501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 199669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16648 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 299683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16660 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 199933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 200029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16680 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 266897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16684 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 133481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 200293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16692 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 600949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 200437)⟩
end Erdos203Work.SmallBound
