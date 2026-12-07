import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036672 (j : Fin 96) (h : (36672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36672 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 586769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36678 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1760593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36682 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5942647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 440221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36694 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 880681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 660547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 660619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36702 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1981963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36718 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3965653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36726 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 587633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 440773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 661267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36738 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 15871249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36742 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 881833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 440989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36750 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 9408257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36754 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2646361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36766 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1764817)⟩
end Erdos203Work.SmallBound
