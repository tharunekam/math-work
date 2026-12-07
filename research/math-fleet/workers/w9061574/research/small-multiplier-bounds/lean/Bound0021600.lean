import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021600 (j : Fin 96) (h : (21600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21616 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 518809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 518953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21628 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 519097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21630 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 346097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21634 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21636 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 778933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 173177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 519577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21654 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 389791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21676 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 4682233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 390223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21684 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 346961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 260269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43391)⟩
end Erdos203Work.SmallBound
