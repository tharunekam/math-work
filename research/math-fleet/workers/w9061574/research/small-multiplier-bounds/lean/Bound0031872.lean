import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031872 (j : Fin 96) (h : (31872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31876 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 573787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 382549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31888 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 574003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 382693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31894 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4592881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31896 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1148293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31902 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 510449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31906 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4594609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31912 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 765913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31920 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1149157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31926 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31936 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 15521383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31938 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5174119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31942 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1724923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31948 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1725247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31954 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 255641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31956 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1533937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 383533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 383557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191803)⟩
end Erdos203Work.SmallBound
