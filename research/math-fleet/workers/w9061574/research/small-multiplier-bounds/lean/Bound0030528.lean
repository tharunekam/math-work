import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030528 (j : Fin 96) (h : (30528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 366397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30534 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 732841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 244313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 550063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30562 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 978017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30564 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 733561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30568 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 244553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 366853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 733849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 367069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30592 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 734233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 367189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30600 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 4957363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30606 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4407409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30616 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 551107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 734953)⟩
end Erdos203Work.SmallBound
