import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021504 (j : Fin 96) (h : (21504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21504 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 258061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21510 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 344177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21514 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 516361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 258277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 172217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 258421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 172313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21540 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 775477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21544 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 517081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 344753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21552 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 258637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21556 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 2759297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21558 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 517417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21564 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 345041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21568 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 172553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21570 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 776557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21576 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2071393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21580 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 172649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 129499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21586 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 388567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21592 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 518233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21598 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1555129)⟩
end Erdos203Work.SmallBound
