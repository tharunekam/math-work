import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009696 (j : Fin 96) (h : (9696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9696 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 155153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 116437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 174763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 174943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9720 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 155537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9724 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 77801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 175267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9738 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 175303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9742 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 701497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9744 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 155921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 116989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9750 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 175519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9754 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 78041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9768 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 175843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9772 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 312737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9774 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 527851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9786 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 156593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19583)⟩
end Erdos203Work.SmallBound
