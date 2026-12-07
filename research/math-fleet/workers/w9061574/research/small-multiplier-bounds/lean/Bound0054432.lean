import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054432 (j : Fin 96) (h : (54432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54436 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1306489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54438 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2613073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 435593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54454 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 435641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54466 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1307209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54468 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3486017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54480 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2615089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1307833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54498 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2615953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54502 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1744097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54508 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1744289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54510 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 872177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54514 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 981271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54522 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 872369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327163)⟩
end Erdos203Work.SmallBound
