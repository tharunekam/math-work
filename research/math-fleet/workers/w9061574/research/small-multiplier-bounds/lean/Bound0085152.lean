import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085152 (j : Fin 96) (h : (85152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2043817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85168 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6132169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1022053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85182 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1362929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2044633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1022389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85200 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1363217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85204 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1533691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85210 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 681689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85216 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1533907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85228 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 681833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85234 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1022821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85236 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1363793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85242 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2045833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85246 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 681977)⟩
end Erdos203Work.SmallBound
