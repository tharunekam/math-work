import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004704 (j : Fin 96) (h : (4704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4704 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 84691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 56533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4720 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 84979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4722 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 170029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 85087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 85447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4750 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 228049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 85627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 57397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4788 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4798 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 38393)⟩
end Erdos203Work.SmallBound
