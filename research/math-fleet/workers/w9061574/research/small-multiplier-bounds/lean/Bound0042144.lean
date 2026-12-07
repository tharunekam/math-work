import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042144 (j : Fin 96) (h : (42144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42144 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 674321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42150 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4552309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42154 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1348961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42160 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 758899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 506101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 759223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 506173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42184 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2024881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42186 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1012489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42190 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 337529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 759547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42198 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2025553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 506461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 759763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42210 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 506533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 337817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42228 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2280367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42234 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 760231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42238 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5406593)⟩
end Erdos203Work.SmallBound
