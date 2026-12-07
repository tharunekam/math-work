import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093696 (j : Fin 96) (h : (93696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93700 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8995297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1124437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93706 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2248969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93712 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2249113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1686943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93720 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1124653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93736 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4499377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1124869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93748 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 749993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1125013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93754 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1687591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93760 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 20252377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 750137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93768 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1687843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93774 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93780 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4501489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93790 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4501969)⟩
end Erdos203Work.SmallBound
