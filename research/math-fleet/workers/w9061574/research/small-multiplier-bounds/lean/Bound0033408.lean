import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033408 (j : Fin 96) (h : (33408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33408 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 801817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33412 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1069217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33414 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2405881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 267353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 401053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33436 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 267497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33438 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 601903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33442 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1203949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 267593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33450 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7225417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 602227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33466 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 267737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33474 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 602551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 401773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33484 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3616381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33490 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 267929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33492 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 401917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 602983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33502 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 402037)⟩
end Erdos203Work.SmallBound
