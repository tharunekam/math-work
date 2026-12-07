import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053856 (j : Fin 96) (h : (53856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53856 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2585137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53860 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1938997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1292713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53866 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6894977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1292857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 646549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 646573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53884 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1724321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53886 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 13795073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53890 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2586769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53898 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3880729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53904 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 862481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 646909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53914 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 646981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53916 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1941013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53926 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 970687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53928 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3882889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53934 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5177761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53938 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 431513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53944 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 647341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53946 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 863153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107903)⟩
end Erdos203Work.SmallBound
