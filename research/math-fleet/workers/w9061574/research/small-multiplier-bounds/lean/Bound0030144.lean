import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030144 (j : Fin 96) (h : (30144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 361789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30154 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 542791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30156 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 482513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30160 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2171593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30162 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 723913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30174 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1086301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 543223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 362221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30192 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1630423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30198 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 724777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30204 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 483281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30208 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 8700193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30210 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 483377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 362581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30222 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4352113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 241817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 725737)⟩
end Erdos203Work.SmallBound
