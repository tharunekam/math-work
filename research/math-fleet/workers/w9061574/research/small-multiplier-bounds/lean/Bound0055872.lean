import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055872 (j : Fin 96) (h : (55872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55876 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2011573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1341097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55884 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 894161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 335347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55900 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1006219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55902 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 894449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 447257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55914 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1006471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55918 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 447353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 335527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55924 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 447401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55926 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8053489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55932 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2013589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55936 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1342489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55942 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1342633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55948 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6042493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55950 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1007119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55954 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 447641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 671533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 671557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55966 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2014813)⟩
end Erdos203Work.SmallBound
