import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025632 (j : Fin 96) (h : (25632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 205097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 307669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 615577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25650 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 923437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25654 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 615721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25656 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 410513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25660 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 821153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25666 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3285377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 205433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25686 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 616489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25704 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 4935361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25720 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 7407649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25726 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 205817)⟩
end Erdos203Work.SmallBound
