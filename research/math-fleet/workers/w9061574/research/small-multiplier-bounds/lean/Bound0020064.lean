import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020064 (j : Fin 96) (h : (20064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20068 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 160553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 240997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 160697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 241069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 241117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 241141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 964753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20104 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 160841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 241333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20112 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1086103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 362107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 241429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20124 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 322001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20128 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 161033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20130 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 322097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20142 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 483433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20146 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 725293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20148 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 483577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20158 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 362863)⟩
end Erdos203Work.SmallBound
