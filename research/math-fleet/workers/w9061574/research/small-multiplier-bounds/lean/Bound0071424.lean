import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071424 (j : Fin 96) (h : (71424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 571433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71430 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1285759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71440 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5143753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71448 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1714777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71458 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 571673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71460 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6860257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71464 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 571721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71466 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1143473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 857653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71472 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1715353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 857749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71484 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 857821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71490 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1286839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71494 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10295281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71496 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1143953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71502 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4576193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71508 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1287163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71512 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1716313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71518 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1287343)⟩
end Erdos203Work.SmallBound
