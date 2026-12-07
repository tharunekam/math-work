import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059328 (j : Fin 96) (h : (59328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59328 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1423897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59332 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11391937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59334 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 712021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1068103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 712093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1068247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 474809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 712237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59358 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2849233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 712357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59364 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2137141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59370 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 949937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 237509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59386 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3206899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 712669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 237581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1069219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59404 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1069291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1069507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1069543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 713077)⟩
end Erdos203Work.SmallBound
