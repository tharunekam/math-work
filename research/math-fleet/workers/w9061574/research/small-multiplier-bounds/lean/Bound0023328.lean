import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023328 (j : Fin 96) (h : (23328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 279949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23334 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 373361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23340 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 840277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23346 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 373553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23352 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 373649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23358 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 560617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23368 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3785779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23380 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 187049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 280597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23386 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 420967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23392 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 280717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23398 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 187193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 280933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 280957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23416 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 187337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23418 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1124113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23422 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 843229)⟩
end Erdos203Work.SmallBound
