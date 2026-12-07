import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074304 (j : Fin 96) (h : (74304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 891661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1337563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74310 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1188977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 445891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74316 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3567217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 594569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74322 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5351257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 594617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74334 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1189361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74338 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1784137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 892093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74346 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1189553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74350 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1338319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 892237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74356 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 594857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74358 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1784617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74368 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 594953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74374 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1338751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1339003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74392 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2678149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74398 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3571153)⟩
end Erdos203Work.SmallBound
