import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073344 (j : Fin 96) (h : (73344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73344 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1173521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73348 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 586793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73350 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1173617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1320427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73360 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2640997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73368 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 23771557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73374 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1320751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73378 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 587033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 880573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73386 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1174193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73392 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2642149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73398 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3523153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73410 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1321399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 880981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73416 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1174673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 881077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73426 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 587417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 881197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73434 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2643661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 587513)⟩
end Erdos203Work.SmallBound
