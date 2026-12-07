import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042336 (j : Fin 96) (h : (42336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1016089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 169373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42348 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2286847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42354 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 677681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 762499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42366 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 9151273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42370 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1525357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 169493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42376 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2288359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 508549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 508621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42388 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6867019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 508693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 339161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42402 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1017673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 339257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 508909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 169661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42418 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1018057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 509053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 509101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 169709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42430 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 9165097)⟩
end Erdos203Work.SmallBound
