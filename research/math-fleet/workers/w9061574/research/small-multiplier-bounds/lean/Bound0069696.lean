import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069696 (j : Fin 96) (h : (69696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69696 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3345457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69706 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7528357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 836509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69714 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5019481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69720 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6693217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69730 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8925569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69732 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15062329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69738 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5021209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69748 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 13391809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69750 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1255519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69760 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2232353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 837157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 418603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1674457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69774 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1674601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69778 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1256023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69780 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 837373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69786 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1116593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69790 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 33918427)⟩
end Erdos203Work.SmallBound
