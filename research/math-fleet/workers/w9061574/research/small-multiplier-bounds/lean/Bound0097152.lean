import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097152 (j : Fin 96) (h : (97152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1165837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97156 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10492957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1165909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97162 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9327649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97164 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4663921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97168 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 777353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97170 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1554737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1166101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97176 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2332249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97182 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13994353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97186 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4664977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97192 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3498949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97198 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3110369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97204 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 777641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2332969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97216 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 777737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97218 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13999537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97228 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1750123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1166773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97236 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1555793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97246 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 777977)⟩
end Erdos203Work.SmallBound
