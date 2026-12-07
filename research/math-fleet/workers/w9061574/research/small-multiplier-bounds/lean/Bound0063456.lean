import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063456 (j : Fin 96) (h : (63456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63456 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3045937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63468 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3046513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63478 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3046993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 761773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63484 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 27425521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63490 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2031713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63492 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6095329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63498 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3047953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 254021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63508 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 508073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63510 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6097057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 762253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 762277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63526 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1143487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63528 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1524697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 762397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 254141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63540 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2287477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63544 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2033441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63546 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4067009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127103)⟩
end Erdos203Work.SmallBound
