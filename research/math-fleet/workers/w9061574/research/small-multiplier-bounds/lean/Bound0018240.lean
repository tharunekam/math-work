import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018240 (j : Fin 96) (h : (18240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18240 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 291857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18246 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 985339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 146057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18268 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 584609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18270 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 11839609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 146297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18288 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 438937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18310 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 585953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 219757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 439753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18324 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 293201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18328 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 3519169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36671)⟩
end Erdos203Work.SmallBound
