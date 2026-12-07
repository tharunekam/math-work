import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082656 (j : Fin 96) (h : (82656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82656 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2975653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1488007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1488043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82672 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82678 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5952889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82680 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1322897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82684 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 661481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 992317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82696 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1984729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1984777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 992437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 661673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82710 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17865577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82726 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 63534337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1489231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82740 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7943137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82746 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4468339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82750 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2648033)⟩
end Erdos203Work.SmallBound
