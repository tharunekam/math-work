import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027168 (j : Fin 96) (h : (27168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 326101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 326149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27180 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2609377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 489367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27192 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1740353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 217577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27198 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 7833313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 326437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27210 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 489799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 326581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27232 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 653593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 326869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27240 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 435857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27244 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 326941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27262 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1472203)⟩
end Erdos203Work.SmallBound
