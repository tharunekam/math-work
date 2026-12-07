import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006432 (j : Fin 96) (h : (6432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6436 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 1853857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 77269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 77317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6456 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 309937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 77557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6468 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 116443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 77773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6484 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 116731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6490 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6496 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 51977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6508 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 117163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6510 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 625057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6514 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 52121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39163)⟩
end Erdos203Work.SmallBound
