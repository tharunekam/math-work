import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002688 (j : Fin 96) (h : (2688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2688 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 145207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 32413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2706 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 43313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 21737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2718 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 65257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2724 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 98101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 32749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2730 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 98317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 21977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2748 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 175937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2754 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 99181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2770 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 354689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2776 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 355457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16699)⟩
end Erdos203Work.SmallBound
