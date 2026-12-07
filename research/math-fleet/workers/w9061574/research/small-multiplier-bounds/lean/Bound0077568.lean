import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077568 (j : Fin 96) (h : (77568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77568 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4188727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77572 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16755769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77574 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4964801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77578 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1861897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 930973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77590 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2482913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77592 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1241489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 620777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 931237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77608 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77610 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1396999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77616 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1397107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77620 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2794357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 621017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77628 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1863097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 931621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77638 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 621113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77640 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2795077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77646 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3727057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 931837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1863769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77658 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4970177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155327)⟩
end Erdos203Work.SmallBound
