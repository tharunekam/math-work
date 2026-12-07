import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054528 (j : Fin 96) (h : (54528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 654397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 436313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 654541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54546 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1309129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 982063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54562 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1309513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54564 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 654781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 654853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54574 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 982351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54580 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 436649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54586 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1965133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54600 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 873617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54606 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1965853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 218453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54616 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1310809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54618 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3495617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 327739)⟩
end Erdos203Work.SmallBound
