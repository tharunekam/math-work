import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090432 (j : Fin 96) (h : (90432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90436 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1627867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1085269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1085317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90444 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2170681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1085389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90450 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1447217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90454 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1628191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1628227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90460 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1628299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90462 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1447409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90466 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4342417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1085677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90480 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6514633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 542947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90496 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 723977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1085989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90504 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1448081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1086133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90520 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 26070049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543163)⟩
end Erdos203Work.SmallBound
