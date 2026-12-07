import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003552 (j : Fin 96) (h : (3552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 85369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 42709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 42829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 42853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3576 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 171697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3588 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 86137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3594 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 172561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 28793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3600 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 172849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3606 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 57713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3610 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 115553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3612 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 57809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3616 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 173617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3618 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 86857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 29033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3634 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 174481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 14549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 65647)⟩
end Erdos203Work.SmallBound
