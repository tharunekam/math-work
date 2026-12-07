import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056448 (j : Fin 96) (h : (56448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1016083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56452 6) h)
  · exact ⟨3,5,(by norm_num1 : Nat.Prime 109744633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 677533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56470 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4065913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56476 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1355449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56478 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6099733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56490 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1016839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56494 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 451961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 452009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 226013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1356169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56508 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3051487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56526 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2034973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 226133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 339223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56538 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1017703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56542 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2035549)⟩
end Erdos203Work.SmallBound
