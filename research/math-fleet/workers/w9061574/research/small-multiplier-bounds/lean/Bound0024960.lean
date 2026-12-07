import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024960 (j : Fin 96) (h : (24960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24976 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2397793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 299749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24988 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1349407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24990 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 6397697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 99989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25000 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 200009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 600073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25006 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 450127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 300109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25012 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 800417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 200153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25020 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 5404537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25030 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 800993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 300397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25038 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1201873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25044 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 400721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 300589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25050 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2705509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50111)⟩
end Erdos203Work.SmallBound
