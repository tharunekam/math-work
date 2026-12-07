import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070080 (j : Fin 96) (h : (70080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70080 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1121297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70086 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1261567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1261639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1261747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 841189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70104 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1261891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 560873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 841333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 420691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70116 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1682809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70120 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 560969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70122 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2524429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70126 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1683049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 841549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 420799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70138 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3366673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70140 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7575229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 561161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70150 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8979329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70152 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70156 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15153913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1683817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70162 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10103473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70164 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 20207521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70168 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1263079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140351)⟩
end Erdos203Work.SmallBound
