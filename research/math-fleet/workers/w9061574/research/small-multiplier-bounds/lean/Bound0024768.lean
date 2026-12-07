import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024768 (j : Fin 96) (h : (24768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 594457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24774 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1337851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24780 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2378977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 99149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 99173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 297589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24802 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2381089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24804 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 396881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24808 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 793889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24816 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 397073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24822 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1588673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24826 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2383393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 99317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24838 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 12717569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 298093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24844 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 198761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24846 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 447247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 298213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 447463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49727)⟩
end Erdos203Work.SmallBound
