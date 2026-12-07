import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022848 (j : Fin 96) (h : (22848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22858 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1645849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 274333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22866 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1234819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22870 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 182969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22876 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 823573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 411823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 274693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22894 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 549481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22900 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 412219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 274837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 274909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22918 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 733409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 275053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22924 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 412651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22926 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1467329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45887)⟩
end Erdos203Work.SmallBound
