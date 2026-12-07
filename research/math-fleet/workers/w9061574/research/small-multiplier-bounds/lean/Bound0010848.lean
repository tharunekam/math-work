import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010848 (j : Fin 96) (h : (10848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 130261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10858 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 347489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10864 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 260761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10870 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 86969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10876 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 195787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10888 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 196003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 130693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10896 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 261529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 87257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10908 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1178173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10920 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 174737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10936 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 262489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10938 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 787609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 131317)⟩
end Erdos203Work.SmallBound
