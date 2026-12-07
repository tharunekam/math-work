import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051264 (j : Fin 96) (h : (51264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51264 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 820241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51276 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2461297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51286 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1846333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51294 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 923311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 410393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51300 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1846837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51310 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 410489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 307903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 615829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51324 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 923851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 615949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51330 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 821297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51334 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 924031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1232089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51340 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 924139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 616117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51346 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6572417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51352 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 66553489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51358 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 924463)⟩
end Erdos203Work.SmallBound
