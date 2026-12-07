import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081984 (j : Fin 96) (h : (81984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81990 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1311857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 984037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82006 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4428379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82012 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4428703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82014 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 984253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82030 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2953117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 984397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82036 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 656297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1476703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82042 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 106327729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82044 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 984541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82048 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2625569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82050 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1476919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82054 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2625761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1477027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 984733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 984757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82074 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1969801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82078 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 23638753)⟩
end Erdos203Work.SmallBound
