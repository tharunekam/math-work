import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001536 (j : Fin 96) (h : (1536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1536 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 24593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1560 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 24977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1570 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 12569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 12713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 19309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1614 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 19381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 12953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1620 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 29179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 29287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9787)⟩
end Erdos203Work.SmallBound
