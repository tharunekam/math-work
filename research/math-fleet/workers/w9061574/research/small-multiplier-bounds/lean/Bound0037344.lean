import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037344 (j : Fin 96) (h : (37344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37350 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1792849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37356 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1793137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 672499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37362 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2690137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 298937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37368 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 672643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37380 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2691433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37386 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 598193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37390 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 673039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37396 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 8077753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37398 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 897577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37402 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 19150337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37404 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 673291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37408 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 897817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37416 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1347013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37432 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2695177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 299513)⟩
end Erdos203Work.SmallBound
