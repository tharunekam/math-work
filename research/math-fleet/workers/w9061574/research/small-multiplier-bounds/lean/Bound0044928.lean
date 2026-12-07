import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044928 (j : Fin 96) (h : (44928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44934 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1617661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 539269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 539293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44950 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7282063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 359657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 539509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44970 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 539653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44982 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 539797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44992 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 58310929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44998 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 809983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45000 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3240073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45006 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2160337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 810307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45022 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1080553)⟩
end Erdos203Work.SmallBound
