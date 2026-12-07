import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092448 (j : Fin 96) (h : (92448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1664083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92452 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 44932159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1109509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1109653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92476 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2219449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92484 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1109821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1109869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92490 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1479857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92494 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2219881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92496 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4439857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1110013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92502 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2220073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 555043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92508 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6660649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92518 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 740153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92520 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4441009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92526 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1480433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92536 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3331333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92538 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6662809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1110517)⟩
end Erdos203Work.SmallBound
