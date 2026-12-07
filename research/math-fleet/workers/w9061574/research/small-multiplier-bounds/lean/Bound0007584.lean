import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007584 (j : Fin 96) (h : (7584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 136603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7590 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 819829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7594 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 60761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7600 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 243233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 91237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7606 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 365137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 91309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 60953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7620 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 91453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7632 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 488513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7644 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 122321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 91813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7654 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 137791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7660 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 827389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 45979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 138007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7672 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 92077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15359)⟩
end Erdos203Work.SmallBound
