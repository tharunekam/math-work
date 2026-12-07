import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090240 (j : Fin 96) (h : (90240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 361013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1624663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90264 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4332721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1083253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90274 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1083301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90276 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4874959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1625167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90288 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2166937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1625383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1083613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90306 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1444913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1083757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 722537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90318 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4335313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90328 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 722633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90334 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3252061)⟩
end Erdos203Work.SmallBound
