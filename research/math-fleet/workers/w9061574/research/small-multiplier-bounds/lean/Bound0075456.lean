import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075456 (j : Fin 96) (h : (75456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75456 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1207313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75460 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 603689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75462 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2716669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75466 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1811209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 905677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75480 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5434633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75484 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 603881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75490 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3623569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75492 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 905917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 452983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75504 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1359091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75508 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 604073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 906133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75514 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1359271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1359307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75520 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7250017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75522 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1812553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75526 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1359487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 906349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 906421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 604313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 906613)⟩
end Erdos203Work.SmallBound
