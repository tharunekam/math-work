import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079872 (j : Fin 96) (h : (79872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 958549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 958693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79900 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17258617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 639257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79908 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8630173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79912 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 958957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79914 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1917961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79920 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7672417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79924 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2557601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79926 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1438687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 959173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79942 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11511793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79944 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2878021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79950 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 23025889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79960 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 639689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79962 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5117633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79966 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10235777)⟩
end Erdos203Work.SmallBound
