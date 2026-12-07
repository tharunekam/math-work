import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001632 (j : Fin 96) (h : (1632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1632 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 19597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1636 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 78577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1638 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 177013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1656 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 26513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 13337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 20029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 20173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 26993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1690 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 273943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1696 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 13577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 20389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1704 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 27281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 20509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1714 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 13721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1720 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 55073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1722 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 110273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1726 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 559549)⟩
end Erdos203Work.SmallBound
