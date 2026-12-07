import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023616 (j : Fin 96) (h : (23616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23616 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 377873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23620 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1133809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23622 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1275643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 189017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23628 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 567097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23632 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1276183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23640 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1134769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23646 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 378353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 189257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 283909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 283957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23670 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3834703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 284269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23698 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 189593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 284413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23706 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1137937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23710 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 426799)⟩
end Erdos203Work.SmallBound
