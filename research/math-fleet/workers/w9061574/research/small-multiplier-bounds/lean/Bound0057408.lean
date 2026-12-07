import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057408 (j : Fin 96) (h : (57408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57414 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 918641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 459353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57420 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 918737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57424 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1837601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57426 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1033687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57436 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1033867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57438 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4135609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 689317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 459593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57450 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1034119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 689461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57456 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 919313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57460 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 44130049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57462 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 919409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57466 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2068813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 689629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57472 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1379353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57474 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2069101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57478 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1839329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57484 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1034731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57490 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 459929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57496 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1379929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1034983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345019)⟩
end Erdos203Work.SmallBound
