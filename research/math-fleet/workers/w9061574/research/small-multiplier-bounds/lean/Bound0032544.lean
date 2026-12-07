import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032544 (j : Fin 96) (h : (32544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32550 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 585919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 130253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32566 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1563217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 390829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32574 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 521201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32578 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 781897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32580 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 586459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 130349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32592 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 391117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32596 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 782329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32598 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2347129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32602 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 782473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32604 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1565041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 260873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32610 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 521777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 130469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32620 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 260969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 261017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32628 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 130517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32634 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 522161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32638 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 783337)⟩
end Erdos203Work.SmallBound
