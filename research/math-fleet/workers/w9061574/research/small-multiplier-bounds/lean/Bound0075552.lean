import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075552 (j : Fin 96) (h : (75552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1360027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75558 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10880497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75568 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8161453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75570 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1360279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1209233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75582 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1813993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75586 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 604697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75588 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4837697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75598 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1360783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 907213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75606 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75612 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1209809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75618 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4083427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75624 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1815001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 907549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75630 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14521153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75634 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1361431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 605177)⟩
end Erdos203Work.SmallBound
