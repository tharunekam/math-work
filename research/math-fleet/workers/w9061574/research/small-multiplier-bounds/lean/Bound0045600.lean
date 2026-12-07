import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045600 (j : Fin 96) (h : (45600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45600 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1641637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45604 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 820891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45610 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2189329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 364937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 821143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45624 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 547501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45628 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2190193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45634 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2190481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45642 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1095433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 821647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45648 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7395139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45654 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1643581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 547909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 822007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45670 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 365369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45672 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1644229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45676 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1644373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 822223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 548221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45688 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 365513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274171)⟩
end Erdos203Work.SmallBound
