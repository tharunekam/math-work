import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050112 (j : Fin 96) (h : (50112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 601357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50116 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1804213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50118 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1202857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50124 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1804501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50128 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1604129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50140 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1604513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50146 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7221169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50152 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2708263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1203817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50164 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 401321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50166 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2709019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 401417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 903223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 602197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 602221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50190 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 803057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301243)⟩
end Erdos203Work.SmallBound
