import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011424 (j : Fin 96) (h : (11424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11424 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 205651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11430 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 205759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11436 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 274489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11440 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 91529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 206083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11458 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 91673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11466 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 206623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11484 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 183761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 137869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11494 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 91961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 207127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11508 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 736577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23039)⟩
end Erdos203Work.SmallBound
