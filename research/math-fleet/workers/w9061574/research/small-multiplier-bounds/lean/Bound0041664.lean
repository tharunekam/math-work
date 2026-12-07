import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041664 (j : Fin 96) (h : (41664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41664 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 749971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 250027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 250051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41676 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1000249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41680 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 333449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 500197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 250123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41688 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1000537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 500317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 500413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41704 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 750691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41706 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1000969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 333737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 500629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 500677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41724 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1001401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41728 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 667697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41740 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 333929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 751447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41748 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1001977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 501037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41758 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2004433)⟩
end Erdos203Work.SmallBound
