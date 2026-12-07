import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000192 (j : Fin 96) (h : (192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 3547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 2437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 210 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 15193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 2677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 226 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 5449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 2749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 3109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 2153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 274 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 3301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1723)⟩
end Erdos203Work.SmallBound
