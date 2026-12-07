import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071616 (j : Fin 96) (h : (71616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1289287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71628 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11603899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71632 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5157577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 859669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71640 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 30948913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71658 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3439633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71662 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 23218813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 860029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71670 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3440209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71674 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1290151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71676 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1146833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71680 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1290259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 573497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71688 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5161609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71694 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 860341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1720777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 860413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71704 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10325521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71706 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3441937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430267)⟩
end Erdos203Work.SmallBound
