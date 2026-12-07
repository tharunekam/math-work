import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086976 (j : Fin 96) (h : (86976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86976 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3131173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 521923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86992 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12526993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86998 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4697947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87000 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3132037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87004 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4698271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87006 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12529009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1044133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1566307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87024 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1566451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87028 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9399133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87030 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1392497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1566739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 522259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 522283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1566883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87052 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2089273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87058 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9402373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1044733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 522391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174143)⟩
end Erdos203Work.SmallBound
