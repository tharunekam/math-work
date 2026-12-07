import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046656 (j : Fin 96) (h : (46656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46666 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1680013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 560029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1120153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 560149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 560173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46686 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2240977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46698 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2241553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46704 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4483681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46710 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 747377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46714 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 373721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46726 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 10093033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 560797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 560893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46746 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 747953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93503)⟩
end Erdos203Work.SmallBound
