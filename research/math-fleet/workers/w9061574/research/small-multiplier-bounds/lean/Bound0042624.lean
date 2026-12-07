import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042624 (j : Fin 96) (h : (42624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42624 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 682001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42630 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 511573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42634 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1534861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42636 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1023289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 767647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1023577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42654 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1023721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 341273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42660 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 511933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42670 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 18433873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42672 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2304343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42676 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1024249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42678 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2048593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42682 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1536589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 512269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42694 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1366241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42696 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1024729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42700 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1366433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 768727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42714 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 512581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85439)⟩
end Erdos203Work.SmallBound
