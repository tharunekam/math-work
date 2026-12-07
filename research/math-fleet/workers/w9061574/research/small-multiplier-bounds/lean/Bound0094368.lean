import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094368 (j : Fin 96) (h : (94368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 377477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1132477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94374 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1698751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94378 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 755033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94380 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1698859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94392 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2265433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94396 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9062113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94398 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6796729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94402 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6797017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94408 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 755273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1132933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94416 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13596049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 377717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94432 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3399589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94434 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1510961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94438 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4533073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94440 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1699939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 377789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94456 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9067873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94458 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6801049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188927)⟩
end Erdos203Work.SmallBound
