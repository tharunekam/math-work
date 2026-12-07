import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063648 (j : Fin 96) (h : (63648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1527577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63652 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 20623573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63654 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2291581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63658 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 10312759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63660 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1145899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63672 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1018769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 509417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 764149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63682 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2037857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 254741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63688 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 509513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 764293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63696 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13758553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63702 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2293309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1146727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1146763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63712 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4587337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63714 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 27524881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 764629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63720 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1019537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63730 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6882949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63732 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1019729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63736 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2294533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63738 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4079297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127487)⟩
end Erdos203Work.SmallBound
