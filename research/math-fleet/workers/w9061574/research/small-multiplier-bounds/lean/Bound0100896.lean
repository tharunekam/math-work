import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100896 (j : Fin 96) (h : (100896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1816147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100900 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9686497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2421673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100908 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2421817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1816543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100920 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7266313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100926 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3633373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100930 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4844689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100936 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2422489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100942 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5450923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100944 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1615121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1211389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100966 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2423209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100978 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2423497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100984 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3231521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2423689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605947)⟩
end Erdos203Work.SmallBound
