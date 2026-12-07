import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055488 (j : Fin 96) (h : (55488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55492 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1775777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55494 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 887921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 998983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 666013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55510 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 444089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55512 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1332313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 666229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 666301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55528 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3998089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55534 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 444281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 666493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55542 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 888689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55552 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 666637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55564 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1000171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55570 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55576 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7113857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55582 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1333993)⟩
end Erdos203Work.SmallBound
