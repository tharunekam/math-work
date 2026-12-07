import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030624 (j : Fin 96) (h : (30624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 245033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30630 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 367573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 367621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30642 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2206297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 245177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30654 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 490481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 367909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30660 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 490577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 245417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 368149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 368197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 368293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30694 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 245561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30702 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1105309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30706 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1473937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30708 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 737017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30718 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 245753)⟩
end Erdos203Work.SmallBound
