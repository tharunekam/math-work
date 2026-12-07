import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040320 (j : Fin 96) (h : (40320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 483853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40330 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 322649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 968089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40338 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 968137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40344 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 645521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 968377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40350 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1452637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40354 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 726391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 645713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40360 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1937329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40366 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 968809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 968857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40374 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 726751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40378 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 969097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40380 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3876577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 484621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40386 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 646193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40396 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1939057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 727183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 242419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40404 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 969721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 242467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80831)⟩
end Erdos203Work.SmallBound
