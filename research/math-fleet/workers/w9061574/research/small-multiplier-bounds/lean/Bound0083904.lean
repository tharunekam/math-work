import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083904 (j : Fin 96) (h : (83904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83908 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1510363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83910 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1006933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83914 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6041881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83920 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 671369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83928 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2014297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1511047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83958 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6045049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 671753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83976 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5374529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83980 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2687393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83982 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13605247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83986 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4535299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83994 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1511911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83998 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2015977)⟩
end Erdos203Work.SmallBound
