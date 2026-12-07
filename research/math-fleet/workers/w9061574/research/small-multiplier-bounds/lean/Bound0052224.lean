import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052224 (j : Fin 96) (h : (52224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52236 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1253689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52240 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1671713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52242 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 626917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52246 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5015713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52252 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1881109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 418073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52264 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2822311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52276 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2822959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 627349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52290 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 836657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 627541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52300 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2510449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52306 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1883053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 627709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 941671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104639)⟩
end Erdos203Work.SmallBound
