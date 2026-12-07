import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086784 (j : Fin 96) (h : (86784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86788 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 694313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86794 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 694361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1562347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86800 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 694409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86802 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 37498897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 694457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86808 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5555777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86812 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1041757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86814 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3125341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1041829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86820 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1041853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86830 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 694649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86832 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1389329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86838 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4168273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86844 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1042141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86854 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9380341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86856 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1563427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86866 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3127213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86868 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4169713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86872 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3127429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86878 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4170193)⟩
end Erdos203Work.SmallBound
