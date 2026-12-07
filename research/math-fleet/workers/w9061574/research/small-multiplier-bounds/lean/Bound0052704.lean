import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052704 (j : Fin 96) (h : (52704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52704 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2846071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52708 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2846287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52710 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 843377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 210869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52720 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1897957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52728 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2530993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52734 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3796921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52738 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 421913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52740 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2531569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52746 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1898893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 633037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 422057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52758 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2532433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52768 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2532913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 633253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52774 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 949951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52786 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5067553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 633469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52794 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1900621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52798 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 422393)⟩
end Erdos203Work.SmallBound
