import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043680 (j : Fin 96) (h : (43680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43680 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4193377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 786547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 524389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 524509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43710 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7081183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43714 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2098321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43726 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1574173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43738 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 349913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 524893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 525013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43758 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3150649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 525157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262651)⟩
end Erdos203Work.SmallBound
