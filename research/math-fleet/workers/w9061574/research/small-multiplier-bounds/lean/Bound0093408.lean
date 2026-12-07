import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093408 (j : Fin 96) (h : (93408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93408 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1681363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93418 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2989409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93420 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1681579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93426 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5045059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93430 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 747449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93432 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6727177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93436 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 747497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1121317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93444 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5046031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1121389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93450 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1682119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93454 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2242921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93456 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4485937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1121557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1121629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93474 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1495601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93484 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 26923681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93486 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3365533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93490 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 45436627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2243833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93496 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 747977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93498 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 26927713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561019)⟩
end Erdos203Work.SmallBound
