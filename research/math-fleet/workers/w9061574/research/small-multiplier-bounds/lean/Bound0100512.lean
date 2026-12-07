import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100512 (j : Fin 96) (h : (100512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 603103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1206229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1206277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100524 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1608401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1809523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100530 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3619117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100534 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 804281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100536 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9651553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100540 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 804329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100542 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3619549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 603283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100560 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7240393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 603391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100566 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5430619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100570 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4827409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100572 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7241257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2413849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1810423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1810603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1207093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100594 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 804761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100596 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1810747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1207237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100606 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 804857)⟩
end Erdos203Work.SmallBound
