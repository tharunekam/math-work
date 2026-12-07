import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041376 (j : Fin 96) (h : (41376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41376 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 993049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 496669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41406 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 662513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41410 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 7950913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41416 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 331337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 745543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41428 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 994297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41434 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1491661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41442 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6713767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 497389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 497461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 497509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41460 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1492597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41464 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 746371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41466 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2239219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248827)⟩
end Erdos203Work.SmallBound
