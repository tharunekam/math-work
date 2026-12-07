import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060576 (j : Fin 96) (h : (60576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60580 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1090459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60582 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5815969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60592 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1938977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60594 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1090711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 727189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60600 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1090819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 727261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60606 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 969713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60610 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6545989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60616 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2909617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60618 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 19640557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1454953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60630 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1091359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60634 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60636 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2910577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 727717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60646 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6549877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60648 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4366729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60652 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1455673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1091863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 727981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60666 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13104073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121343)⟩
end Erdos203Work.SmallBound
