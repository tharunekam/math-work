import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065088 (j : Fin 96) (h : (65088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 781069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 781117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65094 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3515131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65100 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1041617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1171927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 260453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65118 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3516427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65130 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2344717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65134 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8337281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 260549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65140 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1172539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 260573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65148 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1172683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65154 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 781861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1563817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65166 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9384049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65172 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3519343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 260717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130367)⟩
end Erdos203Work.SmallBound
