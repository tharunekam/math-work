import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070848 (j : Fin 96) (h : (70848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 283397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 850261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70860 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1133777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70866 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6803233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 850453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70872 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2551429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70876 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3402097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1275823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 283541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70888 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2268449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70890 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1276039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70894 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7656661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1276147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 283637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70912 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1701913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70914 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3403921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1276543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70920 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1276579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 851197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1276867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1276903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70942 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2553949)⟩
end Erdos203Work.SmallBound
