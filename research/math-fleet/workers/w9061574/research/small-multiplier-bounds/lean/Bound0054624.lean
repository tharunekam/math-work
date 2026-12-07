import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054624 (j : Fin 96) (h : (54624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54624 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 874001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 437033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54630 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 35400889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54634 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 983431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 655693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 655717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54646 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2950939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1311577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54652 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 27982337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54654 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 983791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 437273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54666 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 874673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54670 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1968157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54672 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 656077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 656221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54690 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2625169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54696 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5250913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54700 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8861563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54702 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1312873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54708 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7878097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54712 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2954503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54718 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 437753)⟩
end Erdos203Work.SmallBound
