import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099648 (j : Fin 96) (h : (99648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99648 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 16143139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1195837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 797273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99664 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1793971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 797417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1794223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99684 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1594961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1595057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99694 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 797561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1794547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99706 6) h)
  · exact ⟨1,6,(by norm_num1 : Nat.Prime 145372807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1196509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99712 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 19144897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99714 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2393161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99718 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2393257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99720 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1196653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99724 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3590101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 797897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1196869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199487)⟩
end Erdos203Work.SmallBound
