import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084768 (j : Fin 96) (h : (84768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2034457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84772 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1017277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1017301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84778 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12208177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84780 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1356497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84784 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2034841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1526167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84796 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4579039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84798 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12211057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84804 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13738411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84808 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2035417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1017781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84820 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2714273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84822 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3053629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84826 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10857857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84828 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 73292257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84838 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2036137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84840 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13744243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84850 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 678809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2036569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84858 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1018309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1018357)⟩
end Erdos203Work.SmallBound
