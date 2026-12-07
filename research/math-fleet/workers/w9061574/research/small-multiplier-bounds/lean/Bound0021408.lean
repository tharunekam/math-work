import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021408 (j : Fin 96) (h : (21408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21408 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1156087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 256957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 257053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21436 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2057953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21438 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1372097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21450 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 386119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21454 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 171641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21466 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1030417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21468 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1545769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21472 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 773029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21474 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 343601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21478 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1030993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21480 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 773317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21484 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 171881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21490 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 171929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 257989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21502 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 688097)⟩
end Erdos203Work.SmallBound
