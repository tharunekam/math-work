import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052608 (j : Fin 96) (h : (52608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52620 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 631453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52626 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 17051149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52636 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1894933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 631717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52644 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 842321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 631789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 315907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52654 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 421241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52656 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2527537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52662 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1895869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 632029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52672 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1896229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 632221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 842993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52690 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 948439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 948547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 632389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105407)⟩
end Erdos203Work.SmallBound
