import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084000 (j : Fin 96) (h : (84000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1008013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84004 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 672041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1008157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1008229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84028 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2016697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84036 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1344593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1008517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84046 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 672377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1008589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84052 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3025909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84058 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 672473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84060 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3026197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84064 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 672521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84072 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2017753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1513387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84082 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2690657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84084 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1345361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84088 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4036273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84094 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2018281)⟩
end Erdos203Work.SmallBound
