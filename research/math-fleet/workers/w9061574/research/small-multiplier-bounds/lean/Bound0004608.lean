import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004608 (j : Fin 96) (h : (4608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4608 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 82963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4620 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 166357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4630 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 37049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4638 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 111337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 55717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4644 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 167221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 111577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 55813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4662 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 74609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 37337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4668 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 224113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 112153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 56149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4690 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 37529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28219)⟩
end Erdos203Work.SmallBound
