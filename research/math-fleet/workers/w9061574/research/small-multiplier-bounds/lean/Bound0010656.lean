import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010656 (j : Fin 96) (h : (10656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10656 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 191827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10662 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 170609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 192007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10678 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 341729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 128173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 128221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10696 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 85577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10710 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 192799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10714 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 257161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 128677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10726 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 85817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 128749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10734 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 171761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10738 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 343649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10740 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 386677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21503)⟩
end Erdos203Work.SmallBound
