import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025536 (j : Fin 96) (h : (25536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 204377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 306661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 460063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25560 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 460099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25566 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 613609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 460387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25588 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1228273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 307093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25594 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 460711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25596 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1228657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25602 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 3686833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25606 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 204857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25612 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 819617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 102461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25620 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 922357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25624 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 8302501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 153763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51263)⟩
end Erdos203Work.SmallBound
