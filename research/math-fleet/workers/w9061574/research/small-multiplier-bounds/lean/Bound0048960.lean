import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048960 (j : Fin 96) (h : (48960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 587749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48984 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2351281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48988 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7054417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48990 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1763677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48994 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 391961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 882019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 588037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49008 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2352433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49012 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4705249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49014 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1176361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 392153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49024 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 392201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49026 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2353297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49030 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1568993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 882703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 588517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 882883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49050 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 10595017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49054 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2354641)⟩
end Erdos203Work.SmallBound
