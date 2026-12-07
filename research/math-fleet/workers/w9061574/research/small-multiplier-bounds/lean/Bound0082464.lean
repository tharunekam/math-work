import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082464 (j : Fin 96) (h : (82464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82464 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 989581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 989629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82470 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1484479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82474 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2639201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82476 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2969173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82486 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1979689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 329957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82494 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1484911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 990013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82504 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2970181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 660137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82518 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8912053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82530 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1485559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82542 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5943097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 660377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 990589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82552 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 990637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82554 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1320881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82558 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1981417)⟩
end Erdos203Work.SmallBound
