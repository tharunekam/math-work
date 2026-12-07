import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037728 (j : Fin 96) (h : (37728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37728 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 679123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 452797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37734 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 452821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37740 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1811569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37744 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1207841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37756 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2038879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37758 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2416577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 453181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 679879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 453301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37780 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 680059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37782 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 604529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37786 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 302297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37788 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37792 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3628129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37794 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1814161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37798 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2041147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37800 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3628897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37810 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1361197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 226903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37818 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 907657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 453877)⟩
end Erdos203Work.SmallBound
