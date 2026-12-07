import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072576 (j : Fin 96) (h : (72576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1161233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72580 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 13935553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 870997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72586 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2613133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72588 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3919807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 580793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72600 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1161617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72604 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1306891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72606 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72610 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 580889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72616 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1307107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72618 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11764279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72630 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3486289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 871621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72636 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1162193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 581177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1307863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72660 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2615797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72664 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3487921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436027)⟩
end Erdos203Work.SmallBound
