import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039648 (j : Fin 96) (h : (39648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 475837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39664 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 317321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39666 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 952009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39670 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1428157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39672 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39676 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3808993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 714223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39684 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2539841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 635057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39696 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1429093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39702 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 635249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39706 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2144179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39708 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2144287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 714943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39720 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4289869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39730 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 715159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39732 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 635729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 476869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39742 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1430749)⟩
end Erdos203Work.SmallBound
