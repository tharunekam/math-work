import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063552 (j : Fin 96) (h : (63552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 254213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63558 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3050833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63562 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2034017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63564 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1017041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63570 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1144279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 762901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63576 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2288773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63582 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1017329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1144603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63594 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 763141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63598 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1144783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63606 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1017713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63610 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3053329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63612 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2290069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63616 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1145107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 763429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63624 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3054001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 763549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63630 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 763573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63634 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63636 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1527289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63640 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1145539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 381859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63646 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1527529)⟩
end Erdos203Work.SmallBound
