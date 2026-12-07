import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018624 (j : Fin 96) (h : (18624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 149033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18630 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1341433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 223621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18636 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1789153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18646 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2013877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18654 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 671581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 447817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18660 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 895729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18664 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 447961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18666 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1792033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18670 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 336079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18672 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 672229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 149417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 224197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18690 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2018629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18694 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 149561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18696 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 673093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18702 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 448873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 336727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18708 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 898033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 224629)⟩
end Erdos203Work.SmallBound
