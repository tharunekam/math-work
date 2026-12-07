import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055104 (j : Fin 96) (h : (55104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55108 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2645233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 991999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55114 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2645521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55120 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 992179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 661477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55126 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5292193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55128 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3528257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55132 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5292769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55134 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 661621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 441113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55140 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 992539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 330907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55152 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 330943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 661909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55162 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7943473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55164 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3971881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55168 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55174 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1324201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55180 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 441449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 993367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55198 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2649553)⟩
end Erdos203Work.SmallBound
