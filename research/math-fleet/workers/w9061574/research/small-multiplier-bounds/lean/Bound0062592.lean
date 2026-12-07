import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062592 (j : Fin 96) (h : (62592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 500777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 751189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62608 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62622 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 36070849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62626 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1503049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 751549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62634 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1503241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 751669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62640 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1002257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62644 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2004641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62646 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1503529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62652 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 12029377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 501257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 751909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62664 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1503961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 752053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62674 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 501401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62680 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6769549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62686 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3385099)⟩
end Erdos203Work.SmallBound
