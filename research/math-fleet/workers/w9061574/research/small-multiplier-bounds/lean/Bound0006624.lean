import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006624 (j : Fin 96) (h : (6624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6630 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 119359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 79621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6636 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 424769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6652 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 159673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 79861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6658 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 359587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6660 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 319729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6670 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 120079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6688 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 321073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 107057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6694 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 80341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6696 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 241093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6700 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 53609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6706 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 53657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 120763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 80557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 80629)⟩
end Erdos203Work.SmallBound
