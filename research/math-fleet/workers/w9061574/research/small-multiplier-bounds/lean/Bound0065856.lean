import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065856 (j : Fin 96) (h : (65856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 790333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65862 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1053809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65866 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 526937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 790429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65872 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9485713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1581673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65908 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 527273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65910 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1054577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65916 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1054673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 791053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65922 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1054769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65926 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2373373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65928 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1582297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65932 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1582393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65938 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3165073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65940 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1055057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1187047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65950 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3165649)⟩
end Erdos203Work.SmallBound
