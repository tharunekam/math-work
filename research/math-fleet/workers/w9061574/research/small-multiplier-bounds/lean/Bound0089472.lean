import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089472 (j : Fin 96) (h : (89472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89476 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 715817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89478 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 17179969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89482 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2863457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89484 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2147641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1073869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89502 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2148073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89506 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3222253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1074109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89518 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1611343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 716249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89532 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3223189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89536 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1611667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89542 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 17192257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89560 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2865953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537403)⟩
end Erdos203Work.SmallBound
