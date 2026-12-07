import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013536 (j : Fin 96) (h : (13536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 162493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 162517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13548 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2194939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 162709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13560 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 488197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13564 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 434081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13570 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 244423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 162997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 163021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13596 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 244747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13600 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 652849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13606 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1306273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13612 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 980137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13614 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 245071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13624 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 109001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13626 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 490573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13630 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 109049)⟩
end Erdos203Work.SmallBound
