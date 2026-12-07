import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083520 (j : Fin 96) (h : (83520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83520 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1336337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83526 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3006973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83550 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1336817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83554 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2673761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83562 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 27074413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83566 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4512619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83568 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4011313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83572 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2674337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1002973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83590 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2674913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83592 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1337489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83596 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1504747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83598 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2006377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83602 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2675297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 668873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83610 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1504999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 501691)⟩
end Erdos203Work.SmallBound
