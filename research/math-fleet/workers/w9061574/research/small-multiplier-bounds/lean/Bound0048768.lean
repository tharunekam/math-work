import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048768 (j : Fin 96) (h : (48768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48774 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 780401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48778 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 878023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48780 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3512233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 878167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48796 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2342257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48804 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3123521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48808 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5271373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48814 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1171561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48816 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2636119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48820 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 585853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 585877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48826 6) h)
  · exact ⟨2,6,(by norm_num1 : Nat.Prime 142379533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48828 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2343793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 585997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48838 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 879103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48840 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3516553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48856 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6253697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48858 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 586309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293179)⟩
end Erdos203Work.SmallBound
