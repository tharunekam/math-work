import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037632 (j : Fin 96) (h : (37632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37636 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 4817537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 451669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37648 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 677683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37650 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1807249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37662 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 903913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37666 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1808017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37668 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 14464897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37674 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 602801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37678 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 904297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37684 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 904441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 452293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37692 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 904633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 301673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37720 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1810609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 679087)⟩
end Erdos203Work.SmallBound
