import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024576 (j : Fin 96) (h : (24576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24576 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1327159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 294997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24586 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 885133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24588 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 590137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24592 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 5312089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24606 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 295429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24624 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2364001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 197033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24636 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 443467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 295693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24646 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1183057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 197273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24660 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 394577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24670 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 197369)⟩
end Erdos203Work.SmallBound
