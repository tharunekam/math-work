import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072288 (j : Fin 96) (h : (72288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72288 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1734937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 867589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72300 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11712763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1301527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72310 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 578489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 578537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 867829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1735753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72324 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1157201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72330 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1301959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72340 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 578729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72342 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1157489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72346 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 578777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72352 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6945889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72354 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1302391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 868453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72372 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1157969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 579017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72378 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3908467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72382 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11726047)⟩
end Erdos203Work.SmallBound
