import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058944 (j : Fin 96) (h : (58944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58944 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 707341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58950 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4244473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58956 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1061227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 353767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58962 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 943409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58966 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1061407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 707677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58980 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2831089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 353911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58986 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2831377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58990 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 471929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1415833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58996 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1415929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1416073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 708109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59010 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9559783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59016 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59028 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3187567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59032 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8500753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59034 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 944561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59038 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1416937)⟩
end Erdos203Work.SmallBound
