import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031488 (j : Fin 96) (h : (31488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31488 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 755737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31494 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 566911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31498 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 755977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31500 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 504017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31504 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1512241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31512 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 504209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31516 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1512817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 378229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31534 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 567631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 378493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 126173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31546 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 12114049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31548 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 567883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31552 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2271817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 378661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31558 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 757417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 378733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31566 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 505073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31570 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 568279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 126317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 378997)⟩
end Erdos203Work.SmallBound
