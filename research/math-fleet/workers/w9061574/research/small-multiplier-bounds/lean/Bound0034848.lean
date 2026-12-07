import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034848 (j : Fin 96) (h : (34848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34852 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1115297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34854 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 627391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34858 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2509849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34860 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1254997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34864 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 418381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34878 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2232257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 418813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 418837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34906 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 10053217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 418909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34918 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 279353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 419053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34924 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 628651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34926 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34930 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 628759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34932 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 838393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34938 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2236097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209659)⟩
end Erdos203Work.SmallBound
