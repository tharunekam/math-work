import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007488 (j : Fin 96) (h : (7488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7488 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 179737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 89989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7504 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 60041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7510 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 60089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7512 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 120209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7516 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 360817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7518 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 406027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7524 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 120401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7528 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 813133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7530 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 90373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7534 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 271261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7536 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 271333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7546 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 271693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7554 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 271981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 90709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7560 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 120977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7576 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 60617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7578 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 409267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 90997)⟩
end Erdos203Work.SmallBound
