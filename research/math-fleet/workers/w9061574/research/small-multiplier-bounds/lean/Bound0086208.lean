import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086208 (j : Fin 96) (h : (86208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1551763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1034581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1034653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86224 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4656151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86230 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6208633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86236 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3104533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1034989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86254 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1035061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86256 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4657879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86260 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 690089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86262 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8281249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86268 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1552843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86274 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1035301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 690233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86280 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9318349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86286 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 27956989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86292 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 41938399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 690377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86298 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4660147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172607)⟩
end Erdos203Work.SmallBound
