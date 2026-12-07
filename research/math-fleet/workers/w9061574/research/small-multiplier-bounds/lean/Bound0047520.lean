import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047520 (j : Fin 96) (h : (47520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 570253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47526 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 760433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47536 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 855667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47538 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7701319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 190181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47548 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2567647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 570613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 570733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47562 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 761009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47566 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2568619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47568 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2283313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47572 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1712629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 190301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 570949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 761297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47584 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1142041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47586 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 761393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47590 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 380729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 380777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47598 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3427129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47602 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1142473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47608 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95231)⟩
end Erdos203Work.SmallBound
