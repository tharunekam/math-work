import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037920 (j : Fin 96) (h : (37920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 455053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37924 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 910201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37926 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 606833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37930 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 7282753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 303497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 455269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 455317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37948 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 303593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 455461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37960 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 303689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 455557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37966 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 683407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37968 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2050327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37972 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3645409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37978 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1215329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37980 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 607697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37984 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 683731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 911689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37992 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 607889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37996 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1367893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 455989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 456037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 456061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 456109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38010 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 608177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76031)⟩
end Erdos203Work.SmallBound
