import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010080 (j : Fin 96) (h : (10080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10080 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 181459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10084 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 80681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10086 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 544699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10092 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 545023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10096 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 80777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 121189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10102 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 969889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 121333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10128 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 486193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10132 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 729577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 182503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 162257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10144 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 324641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10146 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 365293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10150 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 974497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10164 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 162641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10168 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 81353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61051)⟩
end Erdos203Work.SmallBound
