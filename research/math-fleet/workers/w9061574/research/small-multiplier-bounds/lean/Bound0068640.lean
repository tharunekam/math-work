import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068640 (j : Fin 96) (h : (68640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68640 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1235539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68644 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 549161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 549257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68658 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 13182529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68662 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2471869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68670 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1098737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 824269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 824413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68704 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 549641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68710 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3298129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68718 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3710827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 824701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 549833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412411)⟩
end Erdos203Work.SmallBound
