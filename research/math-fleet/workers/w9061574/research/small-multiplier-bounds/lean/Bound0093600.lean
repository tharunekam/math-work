import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093600 (j : Fin 96) (h : (93600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93606 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10109557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93612 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1497809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1123429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93622 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1123477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93628 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1685323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93634 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 749081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93636 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3370933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93640 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 749129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93642 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2247433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93646 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10113877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2247577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93652 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2247673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1123909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93660 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1498577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93664 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4495921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93670 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2997473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93672 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13488913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93676 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2248249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93678 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5058667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93694 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1686511)⟩
end Erdos203Work.SmallBound
