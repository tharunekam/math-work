import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076512 (j : Fin 96) (h : (76512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 918157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 612137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76518 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 49584313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76522 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1836553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 918301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76530 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2755117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76540 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2449313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76542 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2755549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 612377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76548 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5511529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76554 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2755981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76558 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4134187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 918733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76564 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11025361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76566 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1225073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 918877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 918949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76582 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2756989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 919021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 612713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76590 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1378639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76606 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1838569)⟩
end Erdos203Work.SmallBound
