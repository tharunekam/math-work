import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034272 (j : Fin 96) (h : (34272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34272 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 822553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 411421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 411469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34290 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 548657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34294 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 274361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 411613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 411637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34306 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 274457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 411709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34314 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1853011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34320 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2471113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34330 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 617959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34332 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 823993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34336 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 274697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34338 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 824137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34344 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 824281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 412213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 549713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34360 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 274889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206203)⟩
end Erdos203Work.SmallBound
