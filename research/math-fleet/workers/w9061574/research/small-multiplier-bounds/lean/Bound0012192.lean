import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012192 (j : Fin 96) (h : (12192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 146317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 97577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 146389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12210 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 219799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 146677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 146749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12232 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 440389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12234 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 195761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12238 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 587473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 146893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12250 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 98009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12252 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 441109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 98057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12264 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 220771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 147229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 147253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12280 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 221059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 98297)⟩
end Erdos203Work.SmallBound
