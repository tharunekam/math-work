import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079296 (j : Fin 96) (h : (79296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 951637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79306 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17130313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1427563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 951781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 951829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79324 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1427851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1427887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79338 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4284307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 952141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 634841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 634937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 952429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79374 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1270001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 952573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79386 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1270193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476347)⟩
end Erdos203Work.SmallBound
