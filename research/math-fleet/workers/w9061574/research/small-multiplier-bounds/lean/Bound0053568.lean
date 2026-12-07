import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053568 (j : Fin 96) (h : (53568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53568 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2571313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 642877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53574 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 857201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53578 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 428633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 642973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53586 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 13718273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 428777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53598 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 964783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 428873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53610 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3859993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53614 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3860281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1286953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 429017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53628 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53644 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 429161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53650 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10300993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53652 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2897263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53656 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2575537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1287817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 643957)⟩
end Erdos203Work.SmallBound
