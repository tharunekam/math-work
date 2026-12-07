import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098496 (j : Fin 96) (h : (98496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98502 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1576049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98506 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10638757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4728433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98518 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 788153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98524 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2364601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1182397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2364889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 394157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98548 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 788393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98550 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3547837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98554 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7095961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1774027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1182757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98568 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 14193937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1182901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1577297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98584 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4732081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1183093)⟩
end Erdos203Work.SmallBound
