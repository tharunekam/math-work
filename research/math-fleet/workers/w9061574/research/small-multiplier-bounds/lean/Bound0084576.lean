import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084576 (j : Fin 96) (h : (84576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84580 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 676649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84588 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2030137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84592 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4568023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84606 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1353713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84612 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1353809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 676937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2030953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84624 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1015501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84630 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3046717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84634 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 677081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84636 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1354193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2031577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84654 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1354481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84660 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 21673217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84664 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 677321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169343)⟩
end Erdos203Work.SmallBound
