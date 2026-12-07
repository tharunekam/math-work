import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045408 (j : Fin 96) (h : (45408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45408 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3269449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45412 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1634869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45414 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 726641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 545029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45420 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3270313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 363401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45432 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2907713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45436 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 363497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45444 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 727121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45448 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 8726209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45450 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1636237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45456 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 727313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 545533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45462 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 727409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45466 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2182417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1091257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45474 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1091401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45478 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 363833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45486 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2911169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45490 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 545893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 272983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45502 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6552433)⟩
end Erdos203Work.SmallBound
