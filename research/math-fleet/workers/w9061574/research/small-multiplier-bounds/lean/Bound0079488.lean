import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079488 (j : Fin 96) (h : (79488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79492 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 953917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 953941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79498 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8585893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79500 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3816049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 477031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79506 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1272113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 954157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 636137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 954277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79524 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1908601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79530 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2863117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79534 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4294891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79536 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3817777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79540 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2545313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79546 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1431847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79548 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8591293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79552 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2863909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79554 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1272881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79560 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3818929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79564 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1909561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79566 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5092289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79570 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 636569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 477439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79576 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 22918177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1432423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159167)⟩
end Erdos203Work.SmallBound
