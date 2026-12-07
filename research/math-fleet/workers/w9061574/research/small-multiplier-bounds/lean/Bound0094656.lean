import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094656 (j : Fin 96) (h : (94656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94660 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1703899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94666 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9088033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94668 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5112127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94674 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1514801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 757433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94680 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1514897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94684 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 757481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94686 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5113099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94690 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3030113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94692 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1515089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94696 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 757577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1136389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1704763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94710 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1515377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94714 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6819481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94720 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1704979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 568363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1136749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94740 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1705339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1705447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94750 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3032033)⟩
end Erdos203Work.SmallBound
