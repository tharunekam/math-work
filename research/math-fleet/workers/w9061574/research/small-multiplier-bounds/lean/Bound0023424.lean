import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023424 (j : Fin 96) (h : (23424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 187433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23436 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 374993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23440 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1125169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 422083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23452 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 844309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23460 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 11402047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23464 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 187721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 422407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23478 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3803599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23482 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 281797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 422803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23490 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 281893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23494 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 422911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 140983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23500 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 423019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23502 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 376049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 423127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1128433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23514 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 376241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 282229)⟩
end Erdos203Work.SmallBound
