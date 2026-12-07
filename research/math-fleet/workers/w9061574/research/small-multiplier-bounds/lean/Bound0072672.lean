import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072672 (j : Fin 96) (h : (72672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72672 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 872077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72676 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6976993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 872149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72682 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3924883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72684 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1162961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 872269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1308547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72700 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3489649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 872437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72706 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 581657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72718 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 581753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72720 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2617957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72726 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2618173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72736 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2618533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72738 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3491473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1309411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72748 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3928447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72756 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1746169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 873133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 873157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 582137)⟩
end Erdos203Work.SmallBound
