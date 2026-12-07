import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036288 (j : Fin 96) (h : (36288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36288 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 653203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36292 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 6968257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 290393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36300 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2613673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36304 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 290441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36306 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 580913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 653707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36318 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 653743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36324 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 581201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 435949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 435973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36342 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1962523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36348 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1744753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 654499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36366 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 581873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 436477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36376 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 873049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72767)⟩
end Erdos203Work.SmallBound
