import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095616 (j : Fin 96) (h : (95616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95616 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10326637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95620 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 764969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95628 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1721323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95632 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3060257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1147669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95650 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 765209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95652 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2295673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 765257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2295817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95662 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2295913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95670 6) h)
  · exact ⟨5,4,(by norm_num1 : Nat.Prime 247979233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95680 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3444517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 765497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95688 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5167207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95694 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3445021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95698 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15503239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95700 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1531217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95704 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3062561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95706 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4593937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95710 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3445597)⟩
end Erdos203Work.SmallBound
