import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087456 (j : Fin 96) (h : (87456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1049533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87462 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5597633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87468 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14169979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1049677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87474 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12596401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1049773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87484 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1049821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87498 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4724947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87502 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16800577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87504 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1400081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4200433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87510 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1575199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87514 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2800481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1575307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 525127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 525163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1050349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1050421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 525247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87544 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 700361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1400753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175103)⟩
end Erdos203Work.SmallBound
