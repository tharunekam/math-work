import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079104 (j : Fin 96) (h : (79104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 949261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79108 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2531489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79126 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1899049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79128 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1424323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79132 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1899193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1424503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 633161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79146 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5065409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79150 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79152 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1899673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 633257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 949957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 950029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1425079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1425187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79182 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1266929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79186 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 633497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 950269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79194 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1267121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1425583)⟩
end Erdos203Work.SmallBound
