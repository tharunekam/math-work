import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077472 (j : Fin 96) (h : (77472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77472 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1239569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77476 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4183759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 929749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77482 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2479457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77484 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1239761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 929869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77490 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8369029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1395127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77508 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5580649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77514 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1240241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 930229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77520 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 33489073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77532 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11164753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77536 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 620297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 930469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77548 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 620393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77550 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1240817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77560 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1396099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 465379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1396207)⟩
end Erdos203Work.SmallBound
