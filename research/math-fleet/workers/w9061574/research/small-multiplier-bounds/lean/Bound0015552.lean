import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015552 (j : Fin 96) (h : (15552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15556 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 746737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 186709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 186757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15564 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 373561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15582 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 249329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 187069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15594 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 187141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 124793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15604 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 499361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15606 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 280927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15612 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 374713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15634 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15640 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 281539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15642 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 563149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 281647)⟩
end Erdos203Work.SmallBound
