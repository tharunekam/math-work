import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023136 (j : Fin 96) (h : (23136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23136 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 370193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23140 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 740513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23142 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1481153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 277789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23154 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2500741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23158 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 11857409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23164 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1111921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23170 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 185369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 417187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23182 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 741857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 417331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 278269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23190 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 371057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23194 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 417511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23200 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 278413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 278437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 417727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 417763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 278557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23220 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 835957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23224 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23226 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 371633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139387)⟩
end Erdos203Work.SmallBound
