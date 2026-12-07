import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018528 (j : Fin 96) (h : (18528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 222349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18532 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 444793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18538 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 444937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 222493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 222613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18552 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1781089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18556 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 148457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18558 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 890833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18562 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1002403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18564 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 334171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18574 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 594401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 297233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18582 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 668989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18586 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 669133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18592 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 594977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18600 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 297617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18604 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 334891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18606 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 446569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18616 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 335107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 223429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18622 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1005643)⟩
end Erdos203Work.SmallBound
