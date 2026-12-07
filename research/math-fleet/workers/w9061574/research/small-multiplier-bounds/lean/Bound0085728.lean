import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085728 (j : Fin 96) (h : (85728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85734 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8230561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85738 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 65847553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85750 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 686009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1029157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1543879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85776 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4117297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85780 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4117489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85782 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6176377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1544167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85788 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4117873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1029517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85794 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1544311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1544383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85800 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3088837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85806 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1372913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85818 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6178969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514939)⟩
end Erdos203Work.SmallBound
