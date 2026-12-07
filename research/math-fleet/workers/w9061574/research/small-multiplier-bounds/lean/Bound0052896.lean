import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052896 (j : Fin 96) (h : (52896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52896 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 846353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52900 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 423209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 423257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52908 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 952363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52912 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1904869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52918 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2540113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52920 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1905157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52924 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1270201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 423497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52938 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1270537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 635317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 635413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 635533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52962 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10168897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52966 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2542417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52974 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 847601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52978 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1695329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105983)⟩
end Erdos203Work.SmallBound
