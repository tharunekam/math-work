import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062112 (j : Fin 96) (h : (62112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62116 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 23852929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62128 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1491097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62134 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62136 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 994193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 497177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62158 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1118863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62172 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 994769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62178 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3357667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62184 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2238661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1119403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62190 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5970337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1492969)⟩
end Erdos203Work.SmallBound
