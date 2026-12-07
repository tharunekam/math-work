import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001728 (j : Fin 96) (h : (1728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 31231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1738 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 13913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1740 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 125353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1746 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 27953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1750 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 14009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 14057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 31663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1764 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 31771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1776 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 21397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 32203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 21517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 21589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 21613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1818 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 87313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10939)⟩
end Erdos203Work.SmallBound
