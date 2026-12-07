import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027648 (j : Fin 96) (h : (27648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27652 6) h)
  · exact ⟨7,2,(by norm_num1 : Nat.Prime 31856257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 331909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27660 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 442577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27666 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 664009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27672 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 442769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27678 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1771457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 332221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27688 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 498403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27694 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 886241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27706 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 221657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 332509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27712 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 665113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27714 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 997741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27720 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1995913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27730 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 221849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 499267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27738 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 23966497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55487)⟩
end Erdos203Work.SmallBound
