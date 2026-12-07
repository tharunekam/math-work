import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081600 (j : Fin 96) (h : (81600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81600 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3916849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81606 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1305713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 652937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81618 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8814853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81622 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2611937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81624 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1306001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81630 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1469359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81634 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1959241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 326549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 979717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81646 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3919057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 326597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81654 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1959721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 653273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81660 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5879593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81664 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 653321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 490003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81670 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3920209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 326693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81676 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1470187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 980149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 326741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81688 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8822413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 980293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81694 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 653561)⟩
end Erdos203Work.SmallBound
