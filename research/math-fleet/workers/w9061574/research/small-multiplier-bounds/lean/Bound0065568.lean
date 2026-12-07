import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065568 (j : Fin 96) (h : (65568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 786829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65572 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1573753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65578 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 524633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65590 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6296737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65592 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2361349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65598 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 10627039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65602 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 25191553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 787261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 524873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 525017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65628 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3150193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65638 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1575337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1181647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 525257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1575817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65662 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1575913)⟩
end Erdos203Work.SmallBound
