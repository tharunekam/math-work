import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083616 (j : Fin 96) (h : (83616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83620 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9031069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83626 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8028193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1003549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83638 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 669113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1003693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1003741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83646 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3011293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83650 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6022873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83652 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12046033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2007769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83658 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1003957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1004053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83674 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 669401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83682 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2008393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83686 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10711937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83688 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16068289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1004317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2008777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1506619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1004461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83706 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5357249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167423)⟩
end Erdos203Work.SmallBound
