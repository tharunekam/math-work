import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038208 (j : Fin 96) (h : (38208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38212 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 917113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38214 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 611441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 458629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38220 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3669217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 917737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38248 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 19583489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38256 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 612113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38260 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 7346113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38262 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1377469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38266 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2066419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38274 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 459301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38278 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1837393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 459373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 689167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38290 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 306329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 306377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 689383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76607)⟩
end Erdos203Work.SmallBound
