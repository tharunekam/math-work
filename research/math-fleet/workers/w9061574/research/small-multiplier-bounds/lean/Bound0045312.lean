import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045312 (j : Fin 96) (h : (45312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45330 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2175889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45336 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 725393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45340 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1450913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45346 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4353313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45352 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4353889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45358 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1088617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 816499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 544477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 544549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45384 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2904641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45388 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1452449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 363161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45400 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 544837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 363257)⟩
end Erdos203Work.SmallBound
