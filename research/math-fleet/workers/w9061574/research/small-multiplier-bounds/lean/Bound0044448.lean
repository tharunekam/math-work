import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044448 (j : Fin 96) (h : (44448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44454 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2400571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44464 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 355721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 800407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44470 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1423073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44484 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 533821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44488 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 355913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44502 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2848193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 801127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44512 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1424417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44514 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6410161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 534229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 534253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44526 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 712433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 267199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1068889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44538 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2405107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89087)⟩
end Erdos203Work.SmallBound
