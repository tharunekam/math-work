import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048576 (j : Fin 96) (h : (48576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 582973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48582 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1165993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48586 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 388697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 583069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48594 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 874711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 388793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 583213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48604 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 874891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48606 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1166569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48610 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1555553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48612 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1166713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 388937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48618 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1166857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1166953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 291751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48630 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 778097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 583621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48636 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1167289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48642 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1751149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 875647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 583789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48652 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1556897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 583861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 389273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48660 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 31532329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 583981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48666 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1752013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292027)⟩
end Erdos203Work.SmallBound
