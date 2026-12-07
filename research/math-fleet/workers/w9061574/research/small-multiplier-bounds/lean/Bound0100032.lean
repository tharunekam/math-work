import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100032 (j : Fin 96) (h : (100032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100032 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2400793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100036 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5401999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 400157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100044 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1600721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100048 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4802353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100054 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 800441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100056 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1600913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2401513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 400277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100072 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3202337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100086 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2402089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1201117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1801747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4804753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100102 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 43244497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 800873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100110 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1601777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100122 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1601969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100126 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1802287)⟩
end Erdos203Work.SmallBound
