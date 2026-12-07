import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007872 (j : Fin 96) (h : (7872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7872 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 94477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7876 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 283573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 63113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 94693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7896 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 189529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7906 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 142327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7908 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 189817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7912 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 189913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7918 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 63353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7924 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 95101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7930 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 142759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 142903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7944 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 572041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7948 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 254369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 95413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 95461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 63737)⟩
end Erdos203Work.SmallBound
