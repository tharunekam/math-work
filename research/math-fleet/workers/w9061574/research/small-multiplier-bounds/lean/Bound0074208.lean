import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074208 (j : Fin 96) (h : (74208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74208 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4749377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 445279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74214 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4007611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 890653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74224 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5344201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74230 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2672317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74232 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 890797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74236 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1336267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74238 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3563473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74242 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2375777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 296981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 593993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 445507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74254 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 891061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74256 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1782169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 445567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74262 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2673469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74266 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 594137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74268 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4010527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 891277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74274 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4753601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 891349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74280 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 19015937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74284 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 594281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74286 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2674333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 445747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74292 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1188689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74296 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1783129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1337383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74302 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1783273)⟩
end Erdos203Work.SmallBound
