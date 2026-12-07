import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020352 (j : Fin 96) (h : (20352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20352 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 488473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20356 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1099279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20358 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 366463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 244357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20364 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 244381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20370 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1466713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 244669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20394 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 734221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20398 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 163193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 244813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 244861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 244957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 163433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 245173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 368047)⟩
end Erdos203Work.SmallBound
