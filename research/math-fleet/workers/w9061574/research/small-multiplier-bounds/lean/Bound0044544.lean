import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044544 (j : Fin 96) (h : (44544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44548 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 801883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44554 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 356441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44556 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 712913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44562 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4278049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44568 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2406727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 534949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44580 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4279777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44590 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1426913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44592 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1070233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44596 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2408239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 535237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44604 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 713681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44608 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5709953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44628 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 803323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44632 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1071193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 535669)⟩
end Erdos203Work.SmallBound
