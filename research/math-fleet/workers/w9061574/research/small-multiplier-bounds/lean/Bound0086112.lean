import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086112 (j : Fin 96) (h : (86112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86116 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4133617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86118 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4133713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86122 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12401713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86124 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1378001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1550359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1550467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86142 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3101149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1033789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86158 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12406897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86160 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8271457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86176 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2068249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86178 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4653667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1034197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1034221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86188 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4654207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86190 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3102877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86194 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 689561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86202 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4654963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517243)⟩
end Erdos203Work.SmallBound
