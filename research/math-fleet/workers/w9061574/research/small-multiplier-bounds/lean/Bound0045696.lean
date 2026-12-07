import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045696 (j : Fin 96) (h : (45696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45700 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2193649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 822763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 548557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45714 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2194321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 548629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45720 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4937869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45724 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 823051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45726 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1646173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45742 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2470123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 549013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45754 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 823591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45756 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1647253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45760 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2196529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45766 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 13180897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 549229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45772 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2471743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45774 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2929601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45778 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1464929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45780 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 732497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91583)⟩
end Erdos203Work.SmallBound
